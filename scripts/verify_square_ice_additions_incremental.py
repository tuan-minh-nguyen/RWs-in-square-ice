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
elaborations or Lean invocations. Required private client/legacy libraries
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

from square_ice_module_artifacts import (
    artifact_paths, complete_artifacts, generate_module_setup, is_module_source,
)
from square_ice_build_executor import BuildLock

REGISTRY = ROOT / "scripts" / "verify_square_ice_additions.py"
CACHE_FORMAT = 2
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VOLATILE_ENV = {
    "_", "PWD", "OLDPWD", "SHLVL", "NUCLEUS_COMMAND", "TMPDIR", "TMP", "TEMP",
    "PYTHONDONTWRITEBYTECODE", "MPLBACKEND",
}


def audit_names():
    for node in ast.parse(REGISTRY.read_text()).body:
        if (isinstance(node, ast.Assign) and
                any(isinstance(t, ast.Name) and t.id == "AUDITS" for t in node.targets)):
            names = ast.literal_eval(node.value)
            assert isinstance(names, list) and names
            assert len(names) == len(set(names))
            return names
    raise RuntimeError(f"No AUDITS registry in {REGISTRY.relative_to(ROOT)}")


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


def code_only(source: str) -> str:
    """Blank nested block/line comments and strings, preserving positions."""
    out = []
    i = 0
    depth = 0
    string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif string:
            char = source[i]
            out.append("\n" if char == "\n" else " ")
            if char == "\\" and i + 1 < len(source):
                out.append(" ")
                i += 2
                continue
            if char == '"':
                string = False
            i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+\S+\s*$")
SET_OPTION = re.compile(r"^\s*set_option\b")
CHECK = re.compile(r"^\s*#check\b")
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\b")
PRINT_DECL = re.compile(
    r"^\s*#print\s+(?!axioms\b|prefix\b|sig\b|eqns\b|equations\b)\S+\s*$")
SCOPED = re.compile(
    r"^\s*(?:open\b|namespace\b|section\b|end\b|variable!?\s|universe\b|"
    r"noncomputable\s+section\b)")
DELIMITERS = {"(": ")", "[": "]", "{": "}"}
CLOSERS = {value: key for key, value in DELIMITERS.items()}


def delimiter_delta(line, stack):
    """Track only ()/[]/{} opened by one #check, in comment-stripped text."""
    for char in line:
        if char in DELIMITERS:
            stack.append(char)
        elif char in CLOSERS:
            if not stack or stack[-1] != CLOSERS[char]:
                return len(stack), False
            stack.pop()
    return len(stack), True


def audit_path(name):
    return ROOT / "tests" / "square_ice" / name


def log_name(name):
    return f"{name.removesuffix('.lean')}.log"


LOCAL_PREFIXES = ("SquareIce", "Carleson", "PicksTheorem", "tests.square_ice", "development.")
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
    paths.update(root.glob("development/**/*.lean"))
    paths.add(root / "SquareIce.lean")
    modules = {".".join(path.relative_to(root).with_suffix("").parts): path
               for path in sorted(paths)}
    return sorted(paths), modules


def artifact_snapshot(root, work, module, source, modular):
    relative = Path(*module.split(".")).with_suffix(".olean")
    if module.startswith("development."):
        primary = work / "legacy-lib" / relative
    else:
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
        "lean_environment": {key: value for key, value in sorted(env.items())
                             if key not in VOLATILE_ENV},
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
        "artifacts": artifact_snapshot(root, work, module, modules[module], modular[module]),
    } for module in sorted(needed)}
    return {
        "format": CACHE_FORMAT, "registered_audits": list(audits),
        "environment": current_environment(root, env, args, work),
        "source_universe": {path.relative_to(root).as_posix(): sha_file(path) for path in paths},
        "scanned_sources": sorted(
            path.relative_to(root).as_posix() for path in paths
            if not path.relative_to(root).as_posix().startswith(("tests/", "development/"))),
        "source_universe_complete": True,
        "audit_inputs": audit_inputs, "modules": records,
    }


def validate_output(data, label):
    text = data.decode()
    if "declaration uses 'sorry'" in text:
        raise ValueError(f"placeholder output in {label}")
    groups = 0
    for group in re.findall(r"depends on axioms: \[(.*?)\]", text, re.S):
        groups += 1
        used = {item.strip().removesuffix(".{u}")
                for item in group.replace("\n", " ").split(",") if item.strip()}
        if not used <= ALLOWED_AXIOMS:
            raise ValueError(f"nonstandard axioms in {label}: {sorted(used - ALLOWED_AXIOMS)}")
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
                              if not path.startswith(("tests/", "development/")))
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
    groups, combined = [], []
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
            combined.append(data)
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
        "combined_per_audit_sha256": sha_bytes(b"".join(combined)),
        "not_a_new_full_fresh_elaboration_when_reused": reused > 0,
    })
    write_json(cache_dir / "receipt.json", receipt)
    return receipt


def original_batchable(name):
    """The reference-compatible 984-audit scoped-command whitelist."""
    text = audit_path(name).read_text()
    for line in code_only(text).splitlines():
        if not line.strip() or IMPORT.match(line) or SET_OPTION.match(line):
            continue
        if CHECK.match(line) or PRINT_AXIOMS.match(line) or SCOPED.match(line):
            continue
        return False
    return True


def batchable(name):
    """Extend only to ordinary #print and delimiter-balanced multiline #check."""
    if original_batchable(name):
        return True
    text = audit_path(name).read_text()
    check_stack = None
    for line in code_only(text).splitlines():
        if check_stack is not None:
            depth, valid = delimiter_delta(line, check_stack)
            if not valid:
                return False
            if depth == 0:
                check_stack = None
            continue
        if not line.strip() or IMPORT.match(line) or SET_OPTION.match(line):
            continue
        if PRINT_AXIOMS.match(line) or SCOPED.match(line) or PRINT_DECL.match(line):
            continue
        if CHECK.match(line):
            candidate = []
            depth, valid = delimiter_delta(line, candidate)
            if not valid:
                return False
            if depth:
                check_stack = candidate
            continue
        return False
    return check_stack is None


def invoke(path, env):
    proc = subprocess.run(["lean", str(path)], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return proc.returncode, proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, metavar="N",
                        help="Lean processes in flight (default: 2; use 1 serially)")
    parser.add_argument("--batch-size", type=int, default=32, metavar="N",
                        help="maximum safe original audits per bundle (default: 32)")
    parser.add_argument("--audit", action="append", metavar="NAME",
                        help="run only this registered audit; repeat for a targeted check")
    parser.add_argument("--logs", type=Path,
                        default=ROOT / "results" / "formalization" / "verification",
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
    registered = audit_names()
    audits = args.audit or registered
    unknown = sorted(set(audits) - set(registered))
    if unknown:
        parser.error(f"unregistered audits: {', '.join(unknown)}")
    assert len(audits) == len(set(audits))
    logs = args.logs.resolve()
    work = args.work_dir.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    work.mkdir(parents=True, exist_ok=True)

    # Validate the exact conversion to independent imports plus scoped sections.
    sources = {}
    import_lists = {}
    for name in audits:
        text = audit_path(name).read_text()
        code_lines = code_only(text).splitlines()
        assert len(code_lines) == len(text.splitlines()), name
        imports = []
        body = []
        for original, stripped in zip(text.splitlines(), code_lines):
            if IMPORT.match(stripped):
                imports.append(stripped.strip())
            else:
                body.append(original)
        sources[name] = body
        import_lists[name] = imports

    reference_simple = [name for name in audits if original_batchable(name)]
    appended = [name for name in audits
                if name not in reference_simple and batchable(name)]
    simple = reference_simple + appended
    complex_audits = [name for name in audits if name not in simple]
    # Preserve the 31 measured bundles so the added print/check clients have
    # their own A/B artifact. Registry-order output is unchanged either way.
    bundles = [reference_simple[i:i + args.batch_size]
               for i in range(0, len(reference_simple), args.batch_size)]
    bundles.extend(appended[i:i + args.batch_size]
                   for i in range(0, len(appended), args.batch_size))
    items = [("bundle", index, names) for index, names in enumerate(bundles)]
    items.extend(("single", index, [name]) for index, name in enumerate(complex_audits))

    env = os.environ.copy()
    env["LEAN_PATH"] = (str(ROOT / ".lake/build/lib/lean") + ":" +
                        env.get("LEAN_PATH", ""))

    # Keep the legacy development audit reproducible without promoting its
    # older circuit API into the ordinary import graph.  Its qualified module
    # name comes from the canonical directory under ROOT, not a guessed Lean
    # installation search path.  Always rebuild this target privately.
    if "DevelopmentO1O3Audit.lean" in audits:
        relative = Path("development/O1O3/EnclosingCircuitProtection.lean")
        source = ROOT / relative
        if not source.is_file():
            raise SystemExit(f"missing legacy development source: {source}")
        legacy_lib = work / "legacy-lib"
        artifact = legacy_lib / relative.with_suffix(".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        if artifact.exists() or artifact.is_symlink():
            artifact.unlink()
        legacy_build_log = work / "legacy-development-build.log"
        build = subprocess.run(
            ["lean", f"--root={ROOT}", "-DwarningAsError=true",
             "-o", str(artifact), str(source)],
            cwd=ROOT, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        legacy_build_log.write_text(build.stdout)
        if build.returncode:
            raise SystemExit(
                f"legacy development build failed ({build.returncode}); "
                f"see {legacy_build_log}")
        if not artifact.is_file() or artifact.is_symlink() or artifact.stat().st_size == 0:
            raise SystemExit(f"legacy development did not emit a regular olean: {artifact}")
        env["LEAN_PATH"] = str(legacy_lib) + ":" + env["LEAN_PATH"]
        print(f"Prepared private legacy development overlay for DevelopmentO1O3Audit: {legacy_lib}")

    # Some registered audits import a local test-client library directly.
    # These sources are intentionally outside the production umbrella and are
    # therefore not built by build_square_ice_parallel.py.  Recreate every such
    # required client afresh, with the same modular-artifact discipline, rather
    # than trusting a deleted or stale legacy cache.  The separate legacy
    # development overlay above retains its own explicit private root policy.
    local_import = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)\s*$')
    production_sources = [
        *ROOT.glob('SquareIce/**/*.lean'), *ROOT.glob('Carleson/**/*.lean'),
        *ROOT.glob('PicksTheorem/**/*.lean'), ROOT / 'SquareIce.lean']
    production = {'.'.join(path.relative_to(ROOT).with_suffix('').parts): path
                  for path in production_sources}
    required_clients: dict[str, Path] = {}
    ordered_clients: list[str] = []

    def require_client(module: str) -> None:
        if module in production or module in required_clients:
            return
        # The legacy development overlay is handled above.  Ordinary external
        # imports are resolved by LEAN_PATH, not mapped into project sources.
        if not module.startswith('tests.square_ice.'):
            return
        source = ROOT.joinpath(*module.split('.')).with_suffix('.lean')
        if not source.is_file() or source.is_symlink():
            raise SystemExit(f'unresolved local audit-library module: {module}; expected {source}')
        required_clients[module] = source
        text = source.read_text()
        for line in code_only(text).splitlines():
            match = local_import.fullmatch(line)
            if match:
                require_client(match.group(1))
        ordered_clients.append(module)

    for name in audits:
        for line in import_lists[name]:
            match = local_import.fullmatch(line)
            if match:
                require_client(match.group(1))

    client_receipts = []
    with BuildLock(ROOT / '.lake/build/lib/lean/audit-library-build.lock'):
        for module in ordered_clients:
            source = required_clients[module]
            modular = is_module_source(source.read_text())
            relative = source.relative_to(ROOT).with_suffix('.olean')
            final = ROOT / '.lake/build/lib/lean' / relative
            private = work / 'audit-library-artifacts' / relative
            private.parent.mkdir(parents=True, exist_ok=True)
            final.parent.mkdir(parents=True, exist_ok=True)
            assert final.parent.resolve().is_relative_to(ROOT)
            for path in artifact_paths(final, modular):
                if path.exists() or path.is_symlink():
                    path.unlink()
            for path in artifact_paths(private, modular):
                path.unlink(missing_ok=True)
            setup = generate_module_setup(module, modular, work / 'module-setups')
            command = ['lean', f'--root={ROOT}', '-DwarningAsError=true',
                       '-o', str(private), str(source)]
            if setup is not None:
                command.extend(['--setup', str(setup), '--json'])
            try:
                proc = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            finally:
                if setup is not None:
                    setup.unlink(missing_ok=True)
            log_path = work / f'audit-library-{module}.log'
            log_path.write_text(proc.stdout)
            client_receipts.append({
                'module': module, 'source': str(source.relative_to(ROOT)),
                'sourceSha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                'command': command, 'returncode': proc.returncode,
                'log': str(log_path),
            })
            if proc.returncode:
                raise SystemExit(
                    f'fresh audit-library build failed for {module} ({proc.returncode}); '
                    f'see {log_path}\n{proc.stdout[-12000:]}')
            if not complete_artifacts(private, modular):
                raise SystemExit(f'audit-library build did not produce its required regular artifacts: {module}')
            # Companions precede the primary so importers never see a new primary
            # with old or absent companion files.  Failures leave no new primary.
            try:
                for temporary, target in zip(artifact_paths(private, modular),
                                             artifact_paths(final, modular)):
                    if temporary != private:
                        os.replace(temporary, target)
                os.replace(private, final)
            except BaseException:
                for target in artifact_paths(final, modular):
                    target.unlink(missing_ok=True)
                for temporary in artifact_paths(private, modular):
                    temporary.unlink(missing_ok=True)
                raise
            assert complete_artifacts(final, modular)
            client_receipts[-1]['artifactSha256'] = {
                str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in artifact_paths(final, modular)}
    if ordered_clients:
        (work / 'fresh-audit-libraries.json').write_text(
            json.dumps({'fresh': True, 'clients': client_receipts,
                        'excludedFromAuditInvocationCount': len(ordered_clients)},
                       indent=2) + '\n')
        print(f'Freshly built {len(ordered_clients)} local audit-library modules: '
              f'{ordered_clients}. These build invocations are excluded from the audit count.')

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

    # Bundle source includes no original elaborator declarations: the strict
    # white-list above excludes them. Only #check/#print commands are shared.
    for index, names in enumerate(bundles):
        imports = []
        for name in names:
            for line in import_lists[name]:
                if line not in imports:
                    imports.append(line)
        chunks = ["\n".join(imports)]
        for local_index, name in enumerate(names):
            token = hashlib.sha256(f"{index}:{local_index}:{name}".encode()).hexdigest()[:16]
            marker = f"SQUAREICE_AUDIT_BOUNDARY_{token}"
            body = "\n".join(sources[name])
            chunks.append(
                "section\n"
                f"run_cmd Lean.logInfo m!\"{marker}_BEGIN_{local_index}\"\n"
                f"{body}\n"
                f"run_cmd Lean.logInfo m!\"{marker}_END_{local_index}\"\n"
                "end")
        (work / f"bundle-{index:04d}.lean").write_text("\n\n".join(chunks) + "\n")

    def run_originals(names):
        outputs = {}
        returncode = 0
        for name in names:
            code, stdout = invoke(audit_path(name), env)
            outputs[name] = stdout
            if code and not returncode:
                returncode = code
        return returncode, outputs, len(names), True

    def run_item(item):
        kind, index, names = item
        cached_group = cached.get((kind, tuple(names)))
        if cached_group is not None:
            return SimpleNamespace(
                item=item, returncode=0, cached=True, fallback=False,
                outputs={name: cached_blob(cache_dir, cached_group["logs"][name]).decode()
                         for name in names}, processes=0)
        if kind == "single":
            returncode, stdout = invoke(audit_path(names[0]), env)
            return SimpleNamespace(item=item, returncode=returncode,
                                   outputs={names[0]: stdout}, processes=1)
        path = work / f"bundle-{index:04d}.lean"
        returncode, stdout = invoke(path, env)
        (work / f"bundle-{index:04d}.log").write_text(stdout)
        if returncode:
            code, outputs, processes, _ = run_originals(names)
            return SimpleNamespace(item=item, returncode=code, outputs=outputs,
                                   processes=1 + processes, fallback=True)
        try:
            lines = stdout.splitlines(keepends=True)
            positions = {}
            for line_index, line in enumerate(lines):
                match = re.fullmatch(
                    r"SQUAREICE_AUDIT_BOUNDARY_([0-9a-f]{16})_(BEGIN|END)_(\d+)\n?", line)
                if match:
                    token, boundary, local = match.groups()
                    marker = (token, boundary, int(local))
                    if marker in positions:
                        raise ValueError(f"duplicate output boundary: {marker}")
                    positions[marker] = line_index
            outputs = {}
            for local_index, name in enumerate(names):
                token = hashlib.sha256(
                    f"{index}:{local_index}:{name}".encode()).hexdigest()[:16]
                begin = positions[(token, "BEGIN", local_index)]
                end = positions[(token, "END", local_index)]
                if end <= begin:
                    raise ValueError("out-of-order boundary")
                for other_local, other_name in enumerate(names):
                    if other_local <= local_index:
                        continue
                    other_token = hashlib.sha256(
                        f"{index}:{other_local}:{other_name}".encode()).hexdigest()[:16]
                    if positions[(other_token, "BEGIN", other_local)] < end:
                        raise ValueError("nested boundary")
                outputs[name] = "".join(lines[begin + 1:end])
            expected_markers = 2 * len(names)
            if len(positions) != expected_markers:
                raise ValueError(f"expected {expected_markers} boundaries, got {len(positions)}")
            leading = "".join(lines[:positions[(hashlib.sha256(
                f"{index}:0:{names[0]}".encode()).hexdigest()[:16], "BEGIN", 0)]])
            trailing = "".join(lines[positions[(hashlib.sha256(
                f"{index}:{len(names)-1}:{names[-1]}".encode()).hexdigest()[:16],
                "END", len(names)-1)] + 1:])
            if leading or trailing:
                raise ValueError("unexpected output outside audit boundaries")
            return SimpleNamespace(item=item, returncode=0, outputs=outputs,
                                   processes=1, fallback=False)
        except (KeyError, ValueError) as error:
            (work / f"bundle-{index:04d}.boundary-error").write_text(str(error) + "\n")
            code, outputs, processes, _ = run_originals(names)
            return SimpleNamespace(item=item, returncode=code, outputs=outputs,
                                   processes=1 + processes, fallback=True)

    allowed = {"propext", "Classical.choice", "Quot.sound"}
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
            (logs / log_name(name)).write_text(stdout)
            print(stdout, end="")
            if returncode:
                raise SystemExit(f"Lean failed for {audit_path(name).relative_to(ROOT)} "
                                 f"({returncode})")
            if "declaration uses 'sorry'" in stdout:
                raise SystemExit(f"Placeholder in {audit_path(name).relative_to(ROOT)}")
            for group in re.findall(r"depends on axioms: \[(.*?)\]", stdout, re.S):
                used = {s.strip().removesuffix(".{u}")
                        for s in group.replace("\n", " ").split(",") if s.strip()}
                if not used <= allowed:
                    raise SystemExit(f"Nonstandard axioms in {name}: {sorted(used - allowed)}")

    local_sources = [*ROOT.glob("SquareIce/**/*.lean"), *ROOT.glob("Carleson/**/*.lean"),
                     *ROOT.glob("PicksTheorem/**/*.lean"), ROOT / "SquareIce.lean"]
    for path in local_sources:
        source = path.read_text()
        for number, line in enumerate(code_only(source).splitlines(), 1):
            placeholder = re.search(r"\b(sorry|admit|axiom)\b", line)
            unsafe = re.match(
                r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*unsafe\b", line)
            if placeholder or unsafe:
                raise SystemExit(
                    f"Placeholder or declaration at {path.relative_to(ROOT)}:{number}: {line}")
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
    print(f"Batched {len(simple)} safe audits into {len(bundles)} bundles; "
          f"{len(complex_audits)} audits ran independently; {fallbacks} bundles replayed.")
    print(f"Fresh audit Lean invocations including fallback: {process_count}; "
          f"required private library builds are separate.")
    print(f"Execution-group receipt: {cache_dir / 'receipt.json'}")


if __name__ == "__main__":
    main()
