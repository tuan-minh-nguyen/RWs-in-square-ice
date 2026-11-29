#!/usr/bin/env python3
"""Incrementally run the SquareIce audit registry after a successful build.

The uncached ``verify_square_ice_additions.py`` remains the release/archive
check.  This development driver reuses an audit only when its source, full
local import closure, prior log, compiler version, manifest, toolchain and
LEAN_PATH are unchanged.  Every cached log is parsed again for placeholders
and nonstandard axioms, and every local source is scanned on every run.
"""
from pathlib import Path
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import subprocess
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent.parent
REGISTRY = ROOT / "scripts" / "verify_square_ice_additions.py"
CACHE_FORMAT = 1


def audit_names():
    """Read the one canonical registry without executing its Lean driver."""
    for node in ast.parse(REGISTRY.read_text()).body:
        if (isinstance(node, ast.Assign) and
                any(isinstance(target, ast.Name) and target.id == "AUDITS"
                    for target in node.targets)):
            names = ast.literal_eval(node.value)
            assert isinstance(names, list) and names
            assert all(isinstance(name, str) for name in names)
            assert len(names) == len(set(names))
            return names
    raise RuntimeError(f"No AUDITS registry in {REGISTRY.relative_to(ROOT)}")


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


def sha256(data):
    return hashlib.sha256(data).hexdigest()


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--jobs", type=int, default=2, metavar="N",
    help="maximum independent fresh Lean processes (default: 2; use 1 serially)")
parser.add_argument(
    "--audit", action="append", metavar="NAME",
    help="run only this registered audit; repeat for several targeted checks")
parser.add_argument(
    "--logs", type=Path,
    default=ROOT / "results" / "formalization" / "verification",
    help="per-audit log directory (default: the canonical verification directory)")
parser.add_argument(
    "--cache-file", type=Path,
    default=ROOT / ".lake" / "build" / "square-ice-audit-cache-v1.json",
    help="private incremental state (default: under .lake/build, not Git-managed)")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be a positive integer")

LOGS = args.logs.resolve()
CACHE = args.cache_file.resolve()
LOGS.mkdir(parents=True, exist_ok=True)
CACHE.parent.mkdir(parents=True, exist_ok=True)
REGISTERED_AUDITS = audit_names()
AUDITS = args.audit or REGISTERED_AUDITS
unknown_audits = sorted(set(AUDITS) - set(REGISTERED_AUDITS))
if unknown_audits:
    parser.error(f"unregistered audits: {', '.join(unknown_audits)}")
assert len(AUDITS) == len(set(AUDITS))

env = os.environ.copy()
env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean") + os.pathsep + env.get("LEAN_PATH", "")
allowed = {"propext", "Classical.choice", "Quot.sound"}

# Toolchain and dependency configuration are shared by every cache entry.
global_payload = {
    "format": CACHE_FORMAT,
    "lean": subprocess.check_output(["lean", "--version"], text=True),
    "lean_path": env["LEAN_PATH"],
    "files": {
        name: sha256((ROOT / name).read_bytes())
        for name in (
            "lakefile.lean", "lake-manifest.json", "lean-toolchain",
            "scripts/verify_square_ice_additions.py",
            "scripts/verify_square_ice_additions_cached.py",
        )
    },
}
global_hash = sha256(json.dumps(global_payload, sort_keys=True).encode())

# Match build_square_ice.py: source changes invalidate the entire local import
# closure, not merely the directly edited file.
source_roots = (ROOT / "SquareIce", ROOT / "Carleson", ROOT / "PicksTheorem")
module_files = {
    ".".join(path.relative_to(ROOT).with_suffix("").parts): path
    for source_root in source_roots for path in source_root.rglob("*.lean")
}
module_files["SquareIce"] = ROOT / "SquareIce.lean"
import_pattern = re.compile(
    r"^\s*(?:public\s+)?import\s+"
    r"((?:SquareIce|Carleson|PicksTheorem)(?:\.[A-Za-z0-9_']+)*)", re.MULTILINE)
module_text = {name: path.read_text() for name, path in module_files.items()}
source_hashes = {name: sha256(text.encode()) for name, text in module_text.items()}
local_imports = {
    name: tuple(dep for dep in import_pattern.findall(text) if dep in module_files)
    for name, text in module_text.items()
}
cluster_hashes = {}


def cluster_hash(module):
    if module not in cluster_hashes:
        cluster_hashes[module] = sha256((
            global_hash + source_hashes[module] +
            "".join(cluster_hash(dep) for dep in sorted(local_imports[module]))).encode())
    return cluster_hashes[module]


for module in module_files:
    cluster_hash(module)

cache = {"format": CACHE_FORMAT, "global": global_hash, "audits": {}}
try:
    saved = json.loads(CACHE.read_text())
    if saved.get("format") == CACHE_FORMAT and saved.get("global") == global_hash:
        cache["audits"] = saved.get("audits", {})
        assert isinstance(cache["audits"], dict)
except (OSError, ValueError, TypeError, AttributeError):
    pass
# Do not preserve entries for audits removed from the canonical registry.
cache["audits"] = {
    name: entry for name, entry in cache["audits"].items() if name in REGISTERED_AUDITS
}
assert len(REGISTERED_AUDITS) == len(set(REGISTERED_AUDITS))


def log_path(name):
    return LOGS / f"{name.removesuffix('.lean')}.log"


def log_hash(name):
    return sha256(log_path(name).read_bytes())


def fingerprint(name):
    src = ROOT / "tests" / "square_ice" / name
    text = src.read_text()
    dependencies = import_pattern.findall(text)
    return sha256((global_hash + name + sha256(text.encode()) +
                   "".join(cluster_hash(dep) for dep in sorted(dependencies)
                           if dep in module_files)).encode())


def save_cache():
    temporary = CACHE.with_suffix(CACHE.suffix + ".tmp")
    temporary.write_text(json.dumps(cache, sort_keys=True) + "\n")
    temporary.replace(CACHE)


def run_audit(name):
    """Run one audit, or replay a byte-validated result from its exact closure."""
    src = ROOT / "tests" / "square_ice" / name
    expected = fingerprint(name)
    entry = cache["audits"].get(name, {})
    try:
        if (entry.get("fingerprint") == expected and
                entry.get("log_sha256") == log_hash(name)):
            return SimpleNamespace(
                name=name, src=src, returncode=0,
                stdout=log_path(name).read_text(), cached=True,
                fingerprint=expected)
    except (OSError, AttributeError):
        pass
    proc = subprocess.run(["lean", str(src)], cwd=ROOT, env=env,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log_path(name).write_text(proc.stdout)
    return SimpleNamespace(
        name=name, src=src, returncode=proc.returncode, stdout=proc.stdout,
        cached=False, fingerprint=expected)


fresh = 0
cached = 0
with ThreadPoolExecutor(max_workers=args.jobs) as workers:
    # Preserve registration order in the combined record, as the full driver does.
    for result in workers.map(run_audit, AUDITS):
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit(
                f"Lean failed for {result.src.relative_to(ROOT)} ({result.returncode})")
        if "declaration uses 'sorry'" in result.stdout:
            raise SystemExit(f"Placeholder in {result.src.relative_to(ROOT)}")
        for group in re.findall(r"depends on axioms: \[(.*?)\]", result.stdout, re.S):
            used = {item.strip().removesuffix(".{u}")
                    for item in group.replace("\n", " ").split(",") if item.strip()}
            if not used <= allowed:
                raise SystemExit(
                    f"Nonstandard axioms in {result.name}: {sorted(used - allowed)}")
        if result.cached:
            cached += 1
        else:
            fresh += 1
            cache["audits"][result.name] = {
                "fingerprint": result.fingerprint,
                "log_sha256": log_hash(result.name),
            }
            save_cache()

sources = [*ROOT.glob("SquareIce/**/*.lean"), *ROOT.glob("Carleson/**/*.lean"),
           *ROOT.glob("PicksTheorem/**/*.lean"), ROOT / "SquareIce.lean"]
for path in sources:
    source = path.read_text()
    for number, line in enumerate(code_only(source).splitlines(), 1):
        placeholder = re.search(r"\b(sorry|admit|axiom)\b", line)
        unsafe = re.match(r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*unsafe\b", line)
        if placeholder or unsafe:
            raise SystemExit(f"Placeholder or declaration at {path.relative_to(ROOT)}:{number}: {line}")
if args.audit:
    print(f"Selected {len(AUDITS)} of {len(REGISTERED_AUDITS)} registered audits.")
print(f"Verified {len(AUDITS)} audits and scanned {len(sources)} local Lean source files.")
print("Only propext, Classical.choice and Quot.sound occur in audited declarations.")
print(f"Audit execution: {fresh} freshly elaborated, {cached} reused from validated cache.")
