#!/usr/bin/env python3
"""Compile local Lean modules serially or as one part of the CI build."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from build_square_ice_parallel import STATE_VERSION, cluster_hashes, discover
from square_ice_build_executor import BuildLock
from square_ice_module_artifacts import (
    artifact_paths, complete_artifacts, generate_module_setup, is_module_source,
)

WAVES, WORKERS = 4, 4
FINAL = WAVES + 1
STATE = "square-ice-build-state.json"


def partition(local, ordered):
    """Assign each module once. Keep a shared prerequisite in an earlier wave."""
    uses = {m: set() for m in ordered}
    imports = {}
    for m in ordered:
        imports[m] = {m}
        for dep in local[m]:
            uses[dep].add(m)
            imports[m].update(imports[dep])

    # Strict reverse dependency order. Reserve the top of the graph for the
    # runner that imports the umbrella and checks the two manuscript files.
    remaining = sorted(ordered, key=lambda m: (-len(imports[m]), m))
    tail = (len(ordered) + 25) // 26
    limit = (len(ordered) + WAVES * WORKERS - 1) // (WAVES * WORKERS)
    plan = {m: (FINAL, 0) for m in remaining[:tail]}
    remaining = remaining[tail:]
    for stage in range(WAVES, 0, -1):
        coverage = [set() for _ in range(WORKERS)]
        sizes = [0] * WORKERS
        owner = {}
        earlier = []
        for m in remaining:
            consumers = {owner[d] for d in uses[m] if d in owner}
            if not consumers:
                # Prefer a lightly loaded worker with common imports.
                worker = min((i for i in range(WORKERS) if sizes[i] < limit),
                             key=lambda i: (len(coverage[i]) + sizes[i] +
                                            2 * len(imports[m] - coverage[i])),
                             default=None)
            else:
                worker = next(iter(consumers)) if len(consumers) == 1 else None
            if worker is None or sizes[worker] == limit:
                owner[m] = None
                earlier.append(m)
            else:
                owner[m] = worker
                plan[m] = stage, worker
                sizes[worker] += 1
                coverage[worker].update(imports[m])
        remaining = earlier
    plan.update({m: (0, 0) for m in remaining})
    for m in ordered:
        for dep in local[m]:
            if plan[dep] != plan[m] and plan[dep][0] >= plan[m][0]:
                raise RuntimeError(f"invalid build order for {dep} and {m}")
    return plan


def copy_file(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.unlink(missing_ok=True)
    try:
        os.link(src, dst)
    except OSError:
        shutil.copyfile(src, dst)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--incremental", action="store_true")
    parser.add_argument("--stage", type=int, choices=range(FINAL + 1))
    parser.add_argument("--worker", type=int, choices=range(WORKERS), default=0)
    parser.add_argument("--collect-only", action="store_true")
    args = parser.parse_args()
    stage = args.stage
    if args.collect_only and stage != FINAL:
        parser.error("only the last stage can collect a failed build")
    if args.worker and stage in (None, 0, FINAL):
        parser.error("this stage has only one worker")
    root = Path(__file__).resolve().parent.parent
    out = root / ".lake/build/lib/lean"
    files, texts, local, ordered = discover(root)
    hashes, config = cluster_hashes(root, files, texts, local, ordered)
    modular = {m: is_module_source(texts[m]) for m in ordered}
    paths = {m: files[m].relative_to(root).with_suffix(".olean") for m in ordered}
    state_path = out / STATE
    temp = Path(os.environ["RUNNER_TEMP"]) if stage is not None else None

    def write_state(path, entries):
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps({"format": STATE_VERSION, "config": config,
                                   "modules": entries}, sort_keys=True) + "\n")
        tmp.replace(path)

    def transfer(m, src, dest):
        for path in artifact_paths(paths[m], modular[m]):
            copy_file(src / path, dest / path)

    valid = {}

    def restore(folder):
        try:
            saved = json.loads((folder / STATE).read_text())
            if (saved["format"] != STATE_VERSION or saved["config"] != config or
                    not isinstance(saved["modules"], dict)):
                raise ValueError("build configuration mismatch")
        except (OSError, ValueError, TypeError, KeyError) as exc:
            if folder != out:
                raise RuntimeError(f"invalid build objects in {folder}") from exc
            print(f"Local cache unavailable ({exc}).", flush=True)
            return
        for m, digest in saved["modules"].items():
            if (m in hashes and digest == hashes[m] and
                    complete_artifacts(folder / paths[m], modular[m])):
                if folder != out:
                    transfer(m, folder, out)
                valid[m] = digest

    with BuildLock(out / "square-ice-parallel-build.lock"):
        if args.incremental or stage == 0:
            restore(out)
        if stage:
            # download-artifact extracts a single match directly into the
            # destination and multiple matches into named subdirectories.
            incoming = temp / "incoming"
            if (incoming / STATE).is_file():
                restore(incoming)
            for part in sorted(incoming.glob("objects-*-*")):
                if int(part.name.split("-")[1]) < stage:
                    restore(part)
        # A consumer with an absent prerequisite cannot be reused, even if
        # its own file survived an interrupted build or an incomplete upload.
        for m in ordered:
            if any(d not in valid for d in local[m]):
                valid.pop(m, None)
        if args.collect_only:
            if valid:
                write_state(state_path, valid)
            print(f"Recovered {len(valid)} successfully compiled modules.")
            return

        complete = stage in (None, FINAL) or (stage == 0 and len(ordered) - len(valid) <= 115)
        if stage is not None:
            with open(os.environ["GITHUB_OUTPUT"], "a") as f:
                print(f"complete={str(complete).lower()}", file=f)
        if complete:
            selected = ordered
        else:
            plan = partition(local, ordered)
            selected = [m for m in ordered if plan[m] == (stage, args.worker)]
        fresh = [m for m in selected if m not in valid]
        print(f"{len(valid)} cached, {len(fresh)} to compile here, {len(ordered)} total.",
              flush=True)
        write_state(state_path, valid)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(out), env.get("LEAN_PATH"))))
        try:
            for m in fresh:
                missing = [d for d in local[m] if d not in valid]
                if missing:
                    raise RuntimeError(f"{m}: missing verified imports {missing}")
                target = out / paths[m]
                target.parent.mkdir(parents=True, exist_ok=True)
                print(f"lean {files[m].relative_to(root)}", flush=True)
                start = time.monotonic()
                setup = generate_module_setup(m, modular[m], out / ".module-setups")
                command = ["lean", "-o", str(target), str(files[m])]
                if setup is not None:
                    command.extend(["--setup", str(setup), "--json"])
                try:
                    subprocess.run(command, cwd=root, env=env, check=True)
                    if not complete_artifacts(target, modular[m]):
                        raise RuntimeError(f"incomplete artifacts for {m}")
                except BaseException:
                    for artifact in artifact_paths(target, modular[m]):
                        artifact.unlink(missing_ok=True)
                    raise
                finally:
                    if setup is not None:
                        setup.unlink(missing_ok=True)
                valid[m] = hashes[m]
                write_state(state_path, valid)
                print(f"DONE {m} {time.monotonic() - start:.3f}s", flush=True)
        finally:
            if not complete:
                # Upload only this worker's successful outputs. Stage zero also
                # supplies reusable modules from the previous run to all workers.
                folder = temp / "outgoing"
                exported = valid if stage == 0 else {m: valid[m] for m in fresh if m in valid}
                for m in exported:
                    transfer(m, out, folder)
                write_state(folder / STATE, exported)
        if complete and len(valid) != len(ordered):
            raise RuntimeError("incomplete final build")
        print(f"Verified build state for {len(valid)} modules.", flush=True)


main()
