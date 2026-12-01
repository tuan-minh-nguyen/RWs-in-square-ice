#!/usr/bin/env python3
"""Verify all pending O2 declarations on main, without importing pending O3 code.

Run with the pinned toolchain and Mathlib artifacts:
    lake env python3 development/o2/verify.py
    python3 development/o2/verify.py --plan
    python3 development/o2/verify.py --mathlib-imports

By default every local dependency is rebuilt. With --canonical-cache, only
unchanged canonical modules with an exact transitive source/configuration
hash and recorded artifact digest can be reused. Every pending O2 module
is freshly compiled and the complete axiom audit remains mandatory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / "development" / "o2"
LOCAL = ("SquareIce", "Carleson", "PicksTheorem")
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", re.MULTILINE)
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*")
parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--plan", action="store_true")
mode.add_argument("--mathlib-imports", action="store_true")
parser.add_argument('--canonical-cache', type=Path,
                    help='optional cache for unchanged canonical dependencies only')
args = parser.parse_args()

def discover(root):
    found = {}
    paths = [p for directory in LOCAL for p in (root / directory).rglob("*.lean")]
    if (root / "SquareIce.lean").is_file():
        paths.append(root / "SquareIce.lean")
    for path in sorted(paths):
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        if module in found:
            raise SystemExit(f"Duplicate module within {root}: {module}")
        found[module] = (root, path)
    return found

# A development copy is pending only when no accepted canonical module owns
# its name.  In particular, never let an older development proof displace a
# newer canonical proof merely because both roots contain the same module.
canonical_sources = discover(ROOT)
development_sources = discover(DRAFT)
sources = dict(development_sources)
sources.update(canonical_sources)
superseded = []
for module in sorted(development_sources.keys() & canonical_sources.keys()):
    canonical_root, canonical_path = canonical_sources[module]
    development_root, development_path = development_sources[module]
    canonical_hash = hashlib.sha256(canonical_path.read_bytes()).hexdigest()
    development_hash = hashlib.sha256(development_path.read_bytes()).hexdigest()
    superseded.append({
        "module": module,
        "canonical": str(canonical_path.relative_to(ROOT)),
        "development": str(development_path.relative_to(ROOT)),
        "canonical_sha256": canonical_hash,
        "development_sha256": development_hash,
        "status": "identical duplicate" if canonical_hash == development_hash
                  else "byte-different superseded development copy",
    })
promoted = {entry["module"] for entry in superseded}
if superseded:
    print(json.dumps({"duplicate_discovery": superseded}, indent=2),
          file=sys.stderr, flush=True)

def imports(path):
    result = []
    for line in IMPORT.findall(path.read_text(encoding="utf-8")):
        result.extend(NAME.findall(line.split("--", 1)[0]))
    return result

ordered = []
state = {}
external = set()

def visit(module):
    if module.split(".", 1)[0] not in LOCAL:
        external.add(module)
        return
    if module not in sources:
        raise SystemExit(f"Missing local module: {module}")
    if state.get(module) == 1:
        raise SystemExit(f"Import cycle: {module}")
    if state.get(module) == 2:
        return
    state[module] = 1
    for dep in imports(sources[module][1]):
        visit(dep)
    state[module] = 2
    ordered.append(module)

audit = DRAFT / "tests" / "square_ice" / "O2ManuscriptMultiplierAudit.lean"
visit("SquareIce.Analysis.O2VerificationGate")
for dep in imports(audit):
    visit(dep)
pending = {m for m, (root, _) in sources.items() if root == DRAFT}
if not pending <= set(ordered):
    raise SystemExit(f"Unaudited O2 source modules: {sorted(pending - set(ordered))}")

if args.plan:
    for module in ordered:
        print(module)
    print(f"{len(ordered)} local dependencies, {len(pending)} pending O2 modules, "
          f"{len(promoted)} canonical-over-development duplicates")
    raise SystemExit(0)
if args.mathlib_imports:
    for module in sorted(external):
        if module == "Mathlib" or module.startswith("Mathlib."):
            print(module)
    raise SystemExit(0)

subprocess.run(["python3", "scripts/check_pinned_dependencies.py"], cwd=ROOT, check=True)

def digest(data):
    return hashlib.sha256(data).hexdigest()

# A change in any transitive local source or pinned configuration
# invalidates every affected cached canonical module.
config = digest(json.dumps({
    "version": 1,
    "lean": subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True),
    "files": {name: digest((ROOT / name).read_bytes())
              for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json")},
    "verifier": digest(Path(__file__).read_bytes()),
}, sort_keys=True).encode())
deps = {m: [d for d in imports(sources[m][1]) if d in sources] for m in ordered}
cluster = {}
for m in ordered:
    cluster[m] = digest((config + digest(sources[m][1].read_bytes()) +
                         "".join(cluster[d] for d in sorted(deps[m]))).encode())

cache = args.canonical_cache.resolve() if args.canonical_cache else None
saved = {}
if cache is not None:
    cache.mkdir(parents=True, exist_ok=True)
    try:
        state = json.loads((cache / "state.json").read_text())
        if state["config"] == config:
            saved = dict(state["modules"])
    except (OSError, ValueError, KeyError, TypeError):
        pass

def state_save():
    tmp = cache / "state.json.tmp"
    tmp.write_text(json.dumps({"config": config, "modules": saved}, sort_keys=True))
    tmp.replace(cache / "state.json")

def cache_files(out):
    return [f for f in out.parent.glob(out.name + "*") if f.is_file()]

def cached(module, out):
    entry = saved.get(module, {})
    if entry.get("cluster") != cluster[module] or not out.is_file():
        return False
    files = {f.name: digest(f.read_bytes()) for f in cache_files(out)}
    return bool(files) and files == entry.get("artifacts")

with tempfile.TemporaryDirectory(prefix="square-ice-o2-") as temporary:
    draft_out = Path(temporary)
    # Lean resolves a module's package directory from LEAN_PATH; a
    # separate directory containing the same package name may shadow it.
    # All canonical and draft outputs must therefore share a single staging
    # directory. Cached outputs are copied in only after hash validation.
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(draft_out), *filter(None, [env.get("LEAN_PATH", "")])])
    failed, blocked, passed = {}, {}, set()
    for module in ordered:
        root, path = sources[module]
        is_draft = root == DRAFT
        missing = [d for d in deps[module] if d not in passed]
        if missing:
            blocked[module] = missing
            print(f"BLOCKED {module}: {', '.join(missing)}", flush=True)
            continue
        rel = path.relative_to(root).with_suffix(".olean")
        output = draft_out / rel
        output.parent.mkdir(parents=True, exist_ok=True)
        cached_output = cache / rel if cache is not None and not is_draft else None
        if cached_output is not None and cached(module, cached_output):
            for artifact in cache_files(cached_output):
                shutil.copy2(artifact, output.parent / artifact.name)
            print(f"cached exact canonical {path.relative_to(ROOT)}", flush=True)
            passed.add(module)
            continue
        # Do not leave an older artifact accessible if this source fails.
        for artifact in cache_files(output):
            artifact.unlink()
        if cached_output is not None:
            saved.pop(module, None)
            for artifact in cache_files(cached_output):
                artifact.unlink()
            state_save()
        flags = ["-DwarningAsError=true"] if is_draft else []
        print(f"lean {path.relative_to(ROOT)}", flush=True)
        result = subprocess.run(["lean", f"--root={root}", *flags, "-o", str(output), str(path)],
                                cwd=ROOT, env=env)
        if result.returncode != 0 or not output.is_file():
            failed[module] = result.returncode
            for artifact in cache_files(output):
                artifact.unlink()
            continue
        passed.add(module)
        if cached_output is not None:
            cached_output.parent.mkdir(parents=True, exist_ok=True)
            for artifact in cache_files(output):
                shutil.copy2(artifact, cached_output.parent / artifact.name)
            saved[module] = {"cluster": cluster[module],
                             "artifacts": {f.name: digest(f.read_bytes())
                                           for f in cache_files(cached_output)}}
            state_save()
    # Preserve the complete gate, but do not discard independently checkable
    # declarations merely because an unrelated development failed. Reuse
    # exactly the same axiom-checking command, from the full gate source.
    # The partial audit never converts a failing full run into a success.
    gate = "SquareIce.Analysis.O2VerificationGate"
    gate_source = sources[gate][1].read_text(encoding="utf-8")
    commands = re.findall(r"^audit_o2_module_axioms\s+([A-Za-z0-9_.]+)\s*$",
                          gate_source, flags=re.MULTILINE)
    audited_modules = set(commands)
    # Existing gate commands also cover canonical modules which superseded a
    # development copy.  Keep those audits: dropping them would hide checks.
    expected_modules = (pending | promoted) - {gate}
    if audited_modules != expected_modules or len(commands) != len(audited_modules):
        raise SystemExit(f"O2 gate coverage mismatch: "
                         f"missing={sorted(expected_modules - audited_modules)}, "
                         f"extra={sorted(audited_modules - expected_modules)}")
    audited_draft = set()
    audited_promoted = set()
    partial_audit_ok = False
    if gate in passed:
        audited_draft = pending - {gate}
        audited_promoted = promoted - {gate}
        partial_audit_ok = True
    elif expected_modules & passed:
        ready = [m for m in commands if m in passed]
        audit_body = re.sub(r"^import[^\n]*\n", "", gate_source,
                            flags=re.MULTILINE)
        audit_body = re.sub(r"^audit_o2_module_axioms[^\n]*\n?", "",
                            audit_body, flags=re.MULTILINE)
        partial_audit = draft_out / "O2PartialAudit.lean"
        partial_audit.write_text(
            "".join(f"import {m}\n" for m in ready) + "import Lean\n" +
            audit_body + "\n" +
            "".join(f"audit_o2_module_axioms {m}\n" for m in ready),
            encoding="utf-8")
        print("Audit every elaborated O2 module (partial; full gate still mandatory)",
              flush=True)
        res = subprocess.run(["lean", f"--root={draft_out}",
                              "-DwarningAsError=true", str(partial_audit)],
                             cwd=ROOT, env=env)
        partial_audit_ok = res.returncode == 0
        if partial_audit_ok:
            audited_draft = set(ready) & pending
            audited_promoted = set(ready) & promoted

    # The independent multiplier client depends on only part of the batch.
    # Run it whenever that part elaborates, even if later applications fail.
    client_missing = [d for d in imports(audit) if d in sources and d not in passed]
    client_ok = False
    if not client_missing:
        print("Check literal manuscript multiplier client", flush=True)
        res = subprocess.run(["lean", f"--root={DRAFT}", "-DwarningAsError=true",
                              str(audit)], cwd=ROOT, env=env)
        client_ok = res.returncode == 0
    else:
        print(f"BLOCKED manuscript multiplier client: {', '.join(client_missing)}",
              flush=True)
    print(json.dumps({"passed_draft": sorted(passed & pending),
                      "audited_draft": sorted(audited_draft),
                      "audited_canonical_duplicates": sorted(audited_promoted),
                      "superseded_development_copies": superseded,
                      "partial_axiom_audit_ok": partial_audit_ok,
                      "manuscript_multiplier_client_ok": client_ok,
                      "failed": failed, "blocked": blocked}, indent=2), flush=True)
    if failed or blocked or not partial_audit_ok or not client_ok or gate not in passed:
        raise SystemExit(1)
print("O2 development sources and independent declaration audit passed.")
