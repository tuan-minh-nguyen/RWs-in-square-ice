#!/usr/bin/env python3
"""Verify all pending O2 declarations on main, without importing pending O3 code.

Run with the pinned toolchain and Mathlib artifacts:
    lake env python3 development/o2/verify.py
    python3 development/o2/verify.py --plan
    python3 development/o2/verify.py --mathlib-imports

Every local dependency of the O2 audit is rebuilt from the current checkout
into a fresh output directory. No cached local declaration is accepted as
verification of a changed source. The shared repository build is unchanged.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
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
args = parser.parse_args()

sources = {}
for root in (ROOT, DRAFT):
    paths = [p for directory in LOCAL for p in (root / directory).rglob("*.lean")]
    if (root / "SquareIce.lean").is_file():
        paths.append(root / "SquareIce.lean")
    for path in sorted(paths):
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        if module in sources:
            raise SystemExit(f"Duplicate local module: {module}")
        sources[module] = (root, path)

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
    print(f"{len(ordered)} local dependencies, {len(pending)} pending O2 modules")
    raise SystemExit(0)
if args.mathlib_imports:
    for module in sorted(external):
        if module == "Mathlib" or module.startswith("Mathlib."):
            print(module)
    raise SystemExit(0)

subprocess.run(["python3", "scripts/check_pinned_dependencies.py"], cwd=ROOT, check=True)
with tempfile.TemporaryDirectory(prefix="square-ice-o2-") as temporary:
    out_root = Path(temporary)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(out_root), *filter(None, [env.get("LEAN_PATH", "")])])
    for module in ordered:
        root, path = sources[module]
        output = out_root / path.relative_to(root).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DwarningAsError=true"] if root == DRAFT else []
        print(f"lean {path.relative_to(ROOT)}", flush=True)
        subprocess.run(["lean", f"--root={root}", *flags, "-o", str(output), str(path)],
                       cwd=ROOT, env=env, check=True)
    subprocess.run(["lean", f"--root={DRAFT}", "-DwarningAsError=true", str(audit)],
                   cwd=ROOT, env=env, check=True)
print("O2 development sources and independent declaration audit passed.")
