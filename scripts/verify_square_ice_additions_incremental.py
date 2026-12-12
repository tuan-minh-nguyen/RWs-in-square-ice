#!/usr/bin/env python3
"""Run SquareIce audits with fail-closed, execution-group incremental reuse.

The existing static whitelist and independent fallback are unchanged from
``verify_square_ice_additions_batched.py``. A whole bundle or single audit is
reused only when its ordered members, exact sources, transitive local closure,
regular nonempty artifact bytes (including modular companions), compiler,
dependencies, tools and environment match a complete prior receipt. Immutable
Git heads must form an ancestry chain when they differ. Any prior
receipt/log corruption disables reuse globally. A changed group is freshly
elaborated; unrelated unchanged groups may be reused. Every source and output
is scanned again, and a final snapshot rejects changes during execution.

The first run has no artifact-bearing prior receipt and therefore elaborates
all selected audits. ``--no-reuse`` also forces a fresh baseline. Successful
receipts distinguish ``fresh-registry-baseline`` from
``incremental-revalidation``; reused results are never counted as fresh
elaborations or Lean invocations. Required test modules
are still freshly built before every run and are reported separately. The
unchanged full release gate remains available in
``verify_square_ice_additions_batched.py``.
"""
from pathlib import Path
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
import re
import subprocess
from types import SimpleNamespace
import json
import stat
import sys

ROOT = Path(os.environ.get(
    "SQUARE_ICE_ROOT", Path(__file__).resolve().parent.parent)).resolve()
sys.path.insert(0, str(ROOT / "scripts"))

from square_ice_module_artifacts import artifact_paths, is_module_source
from verify_square_ice_additions_batched import (
    audit_names, audit_path, check_output, code_only, log_name, prepare_audits, scan_sources,
)

REGISTRY = ROOT / "scripts" / "verify_square_ice_additions.py"
CACHE_FORMAT = 2
VOLATILE_ENV = {
    "_", "PWD", "OLDPWD", "SHLVL", "NUCLEUS_COMMAND", "TMPDIR", "TMP", "TEMP",
    "PYTHONDONTWRITEBYTECODE", "MPLBACKEND",
}


def registry_append_only_policy_hash(path):
    """Hash verification logic, excluding only the literal AUDITS assignment.

    Registry membership and ordered group membership are already part of every
    execution-group key. The rest of this file is part of the environment, so
    parser, error handling, axiom policy, output handling and source-scan edits
    still invalidate every group. A nonliteral AUDITS assignment is refused.
    """
    tree = ast.parse(regular_bytes(path).decode())
    body = []
    found = False
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
                isinstance(target, ast.Name) and target.id == "AUDITS"
                for target in node.targets):
            if found:
                raise ValueError("multiple AUDITS assignments")
            found = True
            names = ast.literal_eval(node.value)
            if (not isinstance(names, list)
                    or any(not isinstance(name, str) or not name.endswith(".lean")
                           or "/" in name or ".." in name for name in names)):
                raise ValueError("nonliteral or unsafe AUDITS assignment")
            if len(names) != len(set(names)):
                raise ValueError("duplicate AUDITS entry")
            continue
        body.append(node)
    if not found:
        raise ValueError("missing literal AUDITS assignment")
    module = ast.fix_missing_locations(ast.Module(body=body, type_ignores=[]))
    return sha_bytes(ast.unparse(module).encode())


LOCAL_PREFIXES = ("SquareIce", "Carleson", "PicksTheorem", "tests.square_ice")
LOCAL_IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)\s*$", re.MULTILINE)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def canonical(value):
    return sha_bytes(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def regular_bytes(path, *, nonempty=False):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or stat.S_ISLNK(info.st_mode):
        raise ValueError(f"not a regular non-symlink file: {path}")
    if nonempty and info.st_size == 0:
        raise ValueError(f"empty required file: {path}")
    return path.read_bytes()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + f".tmp-{os.getpid()}")
    temporary.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")
    os.replace(temporary, path)


def local_source_map(root):
    paths = set(root.glob("SquareIce/**/*.lean"))
    paths.update(root.glob("Carleson/**/*.lean"))
    paths.update(root.glob("PicksTheorem/**/*.lean"))
    paths.update(root.glob("tests/square_ice/**/*.lean"))
    paths.add(root / "SquareIce.lean")
    modules = {".".join(path.relative_to(root).with_suffix("").parts): path
               for path in sorted(paths)}
    return sorted(paths), modules


def artifact_snapshot(root, module, modular):
    relative = Path(*module.split(".")).with_suffix(".olean")
    primary = root / ".lake/build/lib/lean" / relative
    result = {"supported": True, "complete": True, "files": {}}
    for path in artifact_paths(primary, modular):
        key = str(path)
        try:
            data = regular_bytes(path, nonempty=True)
        except (OSError, ValueError) as error:
            result["complete"] = False
            result["files"][key] = None
            result["reason"] = str(error)
        else:
            result["files"][key] = sha_bytes(data)
    return result


def current_environment(root, env, args, work):
    executable = Path(subprocess.check_output(["which", "lean"], text=True).strip()).resolve()
    manifest = json.loads(regular_bytes(root / "lake-manifest.json"))
    packages = {row["name"]: {"rev": row.get("rev"), "inputRev": row.get("inputRev")}
                for row in manifest.get("packages", [])}
    tools = [
        "lean-toolchain", "lakefile.lean", "lake-manifest.json",
        "scripts/build_square_ice.py", "scripts/build_square_ice_parallel.py",
        "scripts/square_ice_build_executor.py", "scripts/square_ice_module_artifacts.py",
        "scripts/test_square_ice_build_executor.py", "scripts/test_square_ice_module_artifacts.py",
        "scripts/verify_square_ice_additions_batched.py",
        "scripts/verify_square_ice_additions_incremental.py",
        "scripts/test_square_ice_incremental_driver.py",
    ]
    try:
        head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
        accepted_head = re.fullmatch(r"[0-9a-f]{40}", head) is not None
    except (OSError, subprocess.CalledProcessError):
        head, accepted_head = None, False
    return {
        "audit_root": str(root), "work_dir": str(work),
        "git_head": head, "accepted_immutable_commit": accepted_head,
        "jobs": args.jobs, "batch_size": args.batch_size,
        "lean_version": subprocess.check_output(["lean", "--version"], text=True),
        "lean_executable": str(executable), "lean_executable_sha256": sha_file(executable),
        "python_version": sys.version,
        "driver_sha256": sha_file(Path(__file__).resolve()),
        "registry_append_only_policy_sha256":
            registry_append_only_policy_hash(REGISTRY),
        "tool_hashes": {name: sha_file(root / name) for name in tools},
        "package_revisions": packages,
        "lean_environment_sha256": canonical({
            key: value for key, value in env.items() if key not in VOLATILE_ENV}),
    }


def current_state(root, env, args, work, audits):
    root = root.resolve()
    paths, modules = local_source_map(root)
    module_paths, module_hashes, imports, modular = {}, {}, {}, {}
    for name, path in modules.items():
        data = regular_bytes(path)
        text = data.decode()
        module_paths[name] = str(path.relative_to(root))
        module_hashes[name] = sha_bytes(data)
        imports[name] = tuple(dep for dep in LOCAL_IMPORT.findall(code_only(text)) if dep in modules)
        modular[name] = is_module_source(text)
    clusters, visiting = {}, set()

    def cluster(module):
        if module in clusters:
            return clusters[module]
        if module in visiting:
            raise ValueError(f"local import cycle: {module}")
        visiting.add(module)
        result = canonical({"source": module_hashes[module],
                            "dependencies": {dep: cluster(dep) for dep in sorted(imports[module])}})
        visiting.remove(module)
        clusters[module] = result
        return result

    for module in modules:
        cluster(module)
    audit_inputs, needed = {}, set()
    for name in audits:
        relative = Path("tests/square_ice") / name
        data = regular_bytes(root / relative)
        direct = LOCAL_IMPORT.findall(code_only(data.decode()))
        closure, missing = set(), []

        def visit(module):
            if module in closure:
                return
            closure.add(module)
            for dep in imports[module]:
                visit(dep)

        for module in direct:
            if module.startswith(LOCAL_PREFIXES):
                if module not in modules:
                    missing.append(module)
                else:
                    visit(module)
        needed.update(closure)
        audit_inputs[name] = {
            "source": relative.as_posix(), "source_sha256": sha_bytes(data),
            "closure": sorted(closure), "closure_unresolved": sorted(missing),
            "fingerprint": canonical({
                "name": name, "source": sha_bytes(data),
                "closure": {dep: clusters[dep] for dep in sorted(closure)},
                "missing": sorted(missing),
            }),
        }
    records = {module: {
        "source": module_paths[module], "source_sha256": module_hashes[module],
        "cluster_sha256": clusters[module], "modular": modular[module],
        "artifacts": artifact_snapshot(root, module, modular[module]),
    } for module in sorted(needed)}
    return {
        "format": CACHE_FORMAT, "registered_audits": list(audits),
        "environment": current_environment(root, env, args, work),
        "source_universe": {path.relative_to(root).as_posix(): sha_file(path) for path in paths},
        "scanned_sources": sorted(
            path.relative_to(root).as_posix() for path in paths
            if not path.relative_to(root).as_posix().startswith("tests/")),
        "source_universe_complete": True,
        "audit_inputs": audit_inputs, "modules": records,
    }


def validate_output(data, label):
    groups = check_output(data.decode(), label)
    return {"log_bytes": len(data), "log_sha256": sha_bytes(data), "axiom_groups": groups}


def unit_key(state, kind, names):
    return canonical({"kind": kind, "names": list(names), "audits": {
        name: {
            "input": state["audit_inputs"][name],
            "closure": {module: {
                "cluster": state["modules"][module]["cluster_sha256"],
                "artifacts": state["modules"][module]["artifacts"],
            } for module in state["audit_inputs"][name]["closure"]},
        } for name in names}})


def cached_blob(cache_dir, record):
    relative = record.get("log_blob")
    if not isinstance(relative, str) or Path(relative).is_absolute() or ".." in Path(relative).parts:
        raise ValueError("unsafe cached log path")
    data = regular_bytes(cache_dir / relative)
    info = validate_output(data, "cached audit")
    if info["log_bytes"] != record.get("log_bytes") or info["log_sha256"] != record.get("log_sha256"):
        raise ValueError("cached log size/hash mismatch")
    return data


def previous_groups(cache_dir):
    receipt = json.loads(regular_bytes(cache_dir / "receipt.json"))
    if (receipt.get("format") != CACHE_FORMAT or receipt.get("complete") is not True
            or receipt.get("final_source_scan") is not True
            or receipt.get("final_output_scan") is not True
            or receipt.get("source_universe_complete") is not True):
        raise ValueError("previous cache is not a complete registry execution receipt")
    if receipt.get("kind") not in {"fresh-registry-baseline", "incremental-revalidation"}:
        raise ValueError("unknown previous cache kind")
    if (receipt.get("reused_count_is_elaboration_claim") is not False
            or receipt.get("fresh_count", -1) + receipt.get("reused_count", -1)
            != len(receipt.get("registered_audits", []))):
        raise ValueError("inconsistent previous audit accounting")
    if len(set(receipt["registered_audits"])) != len(receipt["registered_audits"]):
        raise ValueError("duplicate previous audit names")
    universe = receipt.get("source_universe")
    if not isinstance(universe, dict) or not universe:
        raise ValueError("previous complete source universe is absent")
    scanned = receipt.get("scanned_sources")
    expected_scanned = sorted(path for path in universe
                              if not path.startswith("tests/"))
    if scanned != expected_scanned or any(not re.fullmatch(r"[0-9a-f]{64}", value)
                                         for value in universe.values()):
        raise ValueError("previous source universe or scan coverage is incomplete")
    for name in receipt["registered_audits"]:
        inputs = receipt["audit_inputs"][name]
        if universe.get(inputs["source"]) != inputs["source_sha256"]:
            raise ValueError(f"previous audit source is not bound into its source universe: {name}")
        expected = canonical({
            "name": name, "source": inputs["source_sha256"],
            "closure": {module: receipt["modules"][module]["cluster_sha256"]
                        for module in sorted(inputs["closure"])},
            "missing": sorted(inputs["closure_unresolved"]),
        })
        if inputs.get("fingerprint") != expected:
            raise ValueError(f"previous audit fingerprint is inconsistent: {name}")
        for module in inputs["closure"]:
            record = receipt["modules"][module]
            if universe.get(record.get("source")) != record.get("source_sha256"):
                raise ValueError(f"previous module source is not bound into its source universe: {module}")
    groups, seen = {}, set()
    for group in receipt["execution_groups"]:
        kind, names = group["kind"], group["names"]
        if kind not in {"bundle", "single"} or not names or len(set(names)) != len(names):
            raise ValueError("invalid previous execution group")
        if set(names) & seen or any(name not in receipt["registered_audits"] for name in names):
            raise ValueError("previous execution groups do not partition their registry")
        seen.update(names)
        if group.get("key") != unit_key(receipt, kind, names):
            raise ValueError("tampered or internally inconsistent previous group key")
        for name in names:
            record = group["logs"][name]
            cached_blob(cache_dir, record)
        groups[(kind, tuple(names))] = group
    if seen != set(receipt["registered_audits"]):
        raise ValueError("previous execution groups omit an audit")
    return receipt, groups


def cache_plan(cache_dir, state, items, allow_reuse):
    empty = ({}, ["cache reuse disabled"] if not allow_reuse else [])
    if not allow_reuse:
        return empty
    try:
        previous, groups = previous_groups(cache_dir)
        commit_keys = {"git_head", "accepted_immutable_commit"}
        current_env = {key: value for key, value in state["environment"].items()
                       if key not in commit_keys}
        previous_env = {key: value for key, value in previous["environment"].items()
                        if key not in commit_keys}
        if current_env != previous_env:
            return {}, ["compiler/toolchain/environment/tools/work-dir differ"]
        if not (state["environment"].get("accepted_immutable_commit") is True
                and previous["environment"].get("accepted_immutable_commit") is True):
            return {}, ["previous/current immutable accepted Git head is missing"]
        current_head = state["environment"].get("git_head")
        previous_head = previous["environment"].get("git_head")
        if current_head != previous_head:
            ancestry = subprocess.run(
                ["git", "-C", state["environment"]["audit_root"],
                 "merge-base", "--is-ancestor", previous_head, current_head],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if ancestry.returncode != 0:
                return {}, ["current Git history does not descend from the cached accepted head"]
        source_diff = sorted(set(state["source_universe"]) ^ set(previous["source_universe"]))
        source_diff += sorted(name for name in set(state["source_universe"]) & set(previous["source_universe"])
                              if state["source_universe"][name] != previous["source_universe"][name])
    except (OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
        return {}, [f"no complete valid previous baseline: {error}"]
    reuse, reasons = {}, []
    for kind, _, names in items:
        identity = (kind, tuple(names))
        key = unit_key(state, kind, names)
        group = groups.get(identity)
        complete = all(
            not state["audit_inputs"][name]["closure_unresolved"]
            and all(state["modules"][module]["artifacts"].get("supported")
                    and state["modules"][module]["artifacts"].get("complete")
                    for module in state["audit_inputs"][name]["closure"])
            for name in names)
        if (group is not None and group.get("key") == key and complete
                and group.get("fallback") is not True):
            reuse[identity] = group
        elif not complete:
            reasons.append(f"incomplete artifact/dependency closure: {kind}:{','.join(names)}")
        elif group is not None and group.get("fallback") is True:
            reasons.append(f"independent fallback must be requalified: {kind}:{','.join(names)}")
        elif group is None:
            reasons.append(f"new/changed execution group: {kind}:{','.join(names)}")
        else:
            reasons.append(f"source/closure/artifact change: {kind}:{','.join(names)}")
    return reuse, [f"changed source paths: {len(source_diff)}"] + reasons if source_diff else reasons


def save_receipt(cache_dir, state, items, results, cached):
    groups, combined = [], hashlib.sha256()
    for item in items:
        kind, _, names = item
        identity = (kind, tuple(names))
        reused = identity in cached
        logs = {}
        result = results[identity]
        for name in names:
            data = result.outputs[name].encode()
            info = validate_output(data, name)
            digest = info["log_sha256"]
            relative = f"blobs/{digest}.log"
            path = cache_dir / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            if path.exists() or path.is_symlink():
                if regular_bytes(path) != data:
                    raise ValueError(f"cache blob collision or mutation: {path}")
            else:
                temporary = path.with_name(path.name + f".tmp-{os.getpid()}")
                temporary.write_bytes(data)
                os.replace(temporary, path)
            logs[name] = {"log_blob": relative, **info}
            combined.update(data)
        groups.append({"kind": kind, "names": list(names),
                       "key": unit_key(state, kind, names),
                       "mode": "reused" if reused else "fresh",
                       "fallback": getattr(result, "fallback", False) is True, "logs": logs})
    fresh = sum(len(group["names"]) for group in groups if group["mode"] == "fresh")
    reused = len(state["registered_audits"]) - fresh
    receipt = dict(state)
    receipt.update({
        "kind": "incremental-revalidation" if cached else "fresh-registry-baseline",
        "complete": True, "execution_groups": groups,
        "fresh_count": fresh, "reused_count": reused,
        "reused_count_is_elaboration_claim": False,
        "final_source_scan": True, "final_output_scan": True,
        "combined_per_audit_sha256": combined.hexdigest(),
        "not_a_new_full_fresh_elaboration_when_reused": reused > 0,
    })
    write_json(cache_dir / "receipt.json", receipt)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, metavar="N",
                        help="Lean processes in flight (default: 2; use 1 serially)")
    parser.add_argument("--batch-size", type=int, default=32, metavar="N",
                        help="maximum safe original audits per bundle (default: 32)")
    parser.add_argument("--audit", action="append", metavar="NAME",
                        help="run only this registered audit; repeat for a targeted check")
    parser.add_argument("--logs", type=Path,
                        default=ROOT / ".lake" / "build" / "square-ice-audits",
                        help="recovered per-audit log directory")
    parser.add_argument("--work-dir", type=Path,
                        default=ROOT / ".lake" / "build" / "square-ice-audit-bundles",
                        help="private generated bundle sources and complete bundle logs")
    parser.add_argument("--cache-dir", type=Path,
                        default=ROOT / ".lake/build/square-ice-audit-cache-v2",
                        help="validated execution-group cache and immutable audit-log blobs")
    parser.add_argument("--no-reuse", action="store_true",
                        help="freshly elaborate every audit, then replace the complete cache baseline")
    args = parser.parse_args()
    if args.jobs < 1 or args.batch_size < 1:
        parser.error("--jobs and --batch-size must be positive integers")
    registered = audit_names(REGISTRY)
    audits = args.audit or registered
    unknown = sorted(set(audits) - set(registered))
    if unknown:
        parser.error(f"unregistered audits: {', '.join(unknown)}")
    if len(audits) != len(set(audits)):
        parser.error("duplicate audit name")
    logs = args.logs.resolve()
    work = args.work_dir.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    work.mkdir(parents=True, exist_ok=True)

    plan = prepare_audits(ROOT, audits, args.batch_size, work)
    env, items = plan.env, plan.items
    cache_dir = args.cache_dir.resolve()
    cache_dir.mkdir(parents=True, exist_ok=True)
    state = current_state(ROOT, env, args, work, audits)
    cached, cache_reasons = cache_plan(cache_dir, state, items, not args.no_reuse)
    cached_audits = sum(len(identity[1]) for identity in cached)
    print(f"Incremental plan: {len(audits) - cached_audits} audits fresh, "
          f"{cached_audits} reused from exact execution-group hashes.")
    if cache_reasons:
        print(f"Cache invalidation: {cache_reasons[0]}"
              + (f" (+{len(cache_reasons) - 1} more groups)" if len(cache_reasons) > 1 else ""))

    def run_item(item):
        kind, index, names = item
        cached_group = cached.get((kind, tuple(names)))
        if cached_group is not None:
            return SimpleNamespace(
                item=item, returncode=0, cached=True, fallback=False,
                outputs={name: cached_blob(cache_dir, cached_group["logs"][name]).decode()
                         for name in names}, processes=0)
        return plan.run(item)

    process_count = 0
    fallbacks = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        # Submit all work but consume in registry order for a deterministic log.
        ordered_results = {}
        execution_results = {}
        futures = [(item, workers.submit(run_item, item)) for item in items]
        for item, future in futures:
            result = future.result()
            process_count += result.processes
            fallbacks += int(getattr(result, "fallback", False))
            kind, _, names = item
            execution_results[(kind, tuple(names))] = result
            for name in names:
                ordered_results[name] = result
        for name in audits:
            result = ordered_results[name]
            stdout = result.outputs[name]
            returncode = result.returncode
            (logs / log_name(name)).write_text(stdout)
            print(stdout, end="")
            if returncode:
                raise SystemExit(f"Lean failed for {audit_path(name, ROOT).relative_to(ROOT)} "
                                 f"({returncode})")
            try:
                check_output(stdout, name)
            except ValueError as error:
                raise SystemExit(str(error)) from error

    local_sources = scan_sources(ROOT)
    scanned = sorted(path.relative_to(ROOT).as_posix() for path in local_sources)
    if scanned != state["scanned_sources"]:
        raise SystemExit("the source-scan universe changed while the registry ran")
    final_state = current_state(ROOT, env, args, work, audits)
    if final_state != state:
        raise SystemExit("sources, artifacts, toolchain or environment changed while the registry ran")
    receipt = save_receipt(cache_dir, state, items, execution_results, cached)
    print(f"INCREMENTAL_REVALIDATION: {receipt['fresh_count']} freshly elaborated; "
          f"{receipt['reused_count']} exact-cache reused; cached results are not new elaboration.")
    if args.audit:
        print(f"Selected {len(audits)} of {len(registered)} registered audits.")
    print(f"Verified {len(audits)} audits and scanned {len(local_sources)} local Lean source files.")
    print("Only propext, Classical.choice and Quot.sound occur in audited declarations.")
    print(f"Batched {plan.grouped} safe audits into {plan.bundles} bundles; "
          f"{plan.singles} audits ran independently; {fallbacks} bundles replayed.")
    print(f"Fresh audit Lean invocations including fallback: {process_count}; "
          f"required private library builds are separate.")
    print(f"Execution-group receipt: {cache_dir / 'receipt.json'}")


if __name__ == "__main__":
    main()
