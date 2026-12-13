#!/usr/bin/env python3
"""Compile local Lean modules serially or as one part of the CI build."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from square_ice_build_executor import BuildLock, JsonState
from square_ice_module_artifacts import (
    LOCK, STATE, BuildCache, artifact_paths, complete_artifacts, generate_module_setup,
)

WAVES, WORKERS = 4, 4
FINAL = WAVES + 1
TIMINGS = "square-ice-build-times-ms.json"
SCHEDULE = "square-ice-schedule.json"


def read_timings(folder):
    """Durations are optional scheduling hints and never certify an artifact."""
    try:
        values = json.loads((folder / TIMINGS).read_text())
    except (OSError, ValueError):
        return {}
    if not isinstance(values, dict):
        return {}
    return {m: t for m, t in values.items() if type(t) is int and t > 0}


def estimate_ms(source, previous):
    # Earlier CI builds averaged about 3.5 s for a small file and another
    # second per 8 KiB. Bound the effect of stale timings and stalled runners.
    estimate = 3500 + source.stat().st_size // 8
    if previous is None:
        return estimate
    return max(estimate // 2, min(previous, 8 * estimate))


def _pack(local, ordered, costs, tail, load_weight):
    """Pack in reverse dependency order, keeping common imports in earlier waves."""
    uses = {m: set() for m in ordered}
    imports = {}
    for m in ordered:
        imports[m] = {m}
        for dep in local[m]:
            uses[dep].add(m)
            imports[m].update(imports[dep])

    remaining = sorted(ordered, key=lambda m: (-len(imports[m]), m))
    total = sum(costs[m] for m in ordered)
    limit = (total + WAVES * WORKERS - 1) // (WAVES * WORKERS)
    unit = total // max(1, len(ordered))
    plan = {m: (FINAL, 0) for m in remaining[:tail]}
    remaining = remaining[tail:]
    for stage in range(WAVES, 0, -1):
        coverage = [set() for _ in range(WORKERS)]
        loads = [0] * WORKERS
        owner = {}
        earlier = []
        for m in remaining:
            consumers = {owner[d] for d in uses[m] if d in owner}
            if not consumers:
                # A smaller symmetric difference favours shared prerequisites.
                worker = min((i for i in range(WORKERS) if loads[i] < limit),
                             key=lambda i: (load_weight * loads[i] +
                                            unit * len(imports[m] ^ coverage[i])),
                             default=None)
            else:
                worker = next(iter(consumers)) if len(consumers) == 1 else None
            if worker is None or loads[worker] >= limit:
                owner[m] = None
                earlier.append(m)
            else:
                owner[m] = worker
                plan[m] = stage, worker
                loads[worker] += costs[m]
                coverage[worker].update(imports[m])
        remaining = earlier
    plan.update({m: (0, 0) for m in remaining})
    return plan


def check_plan(local, plan):
    if plan.keys() != local.keys():
        raise RuntimeError("incomplete build schedule")
    for m, deps in local.items():
        stage, worker = plan[m]
        workers = 1 if stage in (0, FINAL) else WORKERS
        if stage not in range(FINAL + 1) or worker not in range(workers):
            raise RuntimeError(f"invalid assignment for {m}")
        for dep in deps:
            if plan[dep] != plan[m] and plan[dep][0] >= plan[m][0]:
                raise RuntimeError(f"invalid build order for {dep} and {m}")


def partition(local, ordered, costs=None, cached=()):
    """Compare candidate schedules by summing the slowest worker time in each wave."""
    units = dict.fromkeys(ordered, 1)
    if costs is None:
        costs = units
    fresh = [m for m in ordered if m not in cached]
    deps = {m: [d for d in local[m] if d not in cached] for m in fresh}

    def elapsed(plan):
        loads = [[0] * WORKERS for _ in range(FINAL + 1)]
        for m in fresh:
            stage, worker = plan[m]
            loads[stage][worker] += costs[m]
        return sum(max(row) for row in loads)

    # Keep the original module-count plan as a baseline. In the weighted
    # alternatives, reserve either zero or half a worker's share for the
    # final runner and favour balancing loads over grouping related imports.
    plans = [_pack(local, ordered, units, (len(ordered) + 25) // 26, 1)]
    for tail in (0, len(fresh) // (2 * WAVES * WORKERS)):
        plan = _pack(deps, fresh, costs, tail, 4)
        plan.update(dict.fromkeys(cached, (0, 0)))
        plans.append(plan)
    plan = min(plans, key=elapsed)
    check_plan(local, plan)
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
    cache = BuildCache(root)
    files, local, ordered = cache.files, cache.local, cache.ordered
    hashes, modular, paths = cache.hashes, cache.modular, cache.paths
    state_path = out / STATE
    temp = Path(os.environ["RUNNER_TEMP"]) if stage is not None else None

    def write_state(path, entries):
        JsonState(path, cache.payload(entries)).save()

    def transfer(m, src, dest):
        for path in artifact_paths(paths[m], modular[m]):
            copy_file(src / path, dest / path)

    valid, timings = {}, {}

    def restore(folder):
        matches = cache.matching(folder, required=folder != out)
        if folder != out:
            for m in matches:
                transfer(m, folder, out)
        valid.update(matches)
        if stage in (None, 0, FINAL):
            timings.update({m: t for m, t in read_timings(folder).items() if m in files})

    with BuildLock(out / LOCK):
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
        cache.prune(valid)
        if args.collect_only:
            if valid:
                write_state(state_path, valid)
                JsonState(out / TIMINGS, timings).save()
            print(f"Recovered {len(valid)} successfully compiled modules.")
            return

        complete = stage in (None, FINAL) or (stage == 0 and len(ordered) - len(valid) <= 115)
        if stage is not None:
            with open(os.environ["GITHUB_OUTPUT"], "a") as f:
                print(f"complete={str(complete).lower()}", file=f)
        if complete:
            selected = ordered
        else:
            if stage == 0:
                costs = {m: estimate_ms(files[m], timings.get(m)) for m in ordered}
                plan = partition(local, ordered, costs, valid)
                # Freeze the assignments before compiling. Later workers see
                # different subsets of artifacts and must use this same plan.
                JsonState(temp / "outgoing" / SCHEDULE, plan).save()
            else:
                base = incoming if (incoming / STATE).is_file() else incoming / "objects-0-0"
                slots = json.loads((base / SCHEDULE).read_text())
                plan = {m: tuple(slot) for m, slot in slots.items()}
                check_plan(local, plan)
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
                # A partial compiler output must never inherit stale companions.
                for artifact in artifact_paths(target, modular[m]):
                    artifact.unlink(missing_ok=True)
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
                elapsed = time.monotonic() - start
                timings[m] = max(1, round(1000 * elapsed))
                valid[m] = hashes[m]
                write_state(state_path, valid)
                print(f"DONE {m} {elapsed:.3f}s", flush=True)
        finally:
            if stage in (None, 0, FINAL):
                JsonState(out / TIMINGS, timings).save()
            if not complete:
                # Upload only this worker's successful outputs. Stage zero also
                # supplies reusable modules from the previous run to all workers.
                folder = temp / "outgoing"
                exported = valid if stage == 0 else {m: valid[m] for m in fresh if m in valid}
                for m in exported:
                    transfer(m, out, folder)
                write_state(folder / STATE, exported)
                JsonState(folder / TIMINGS, timings).save()
        if complete and len(valid) != len(ordered):
            raise RuntimeError("incomplete final build")
        print(f"Verified build state for {len(valid)} modules.", flush=True)


if __name__ == "__main__":
    main()
