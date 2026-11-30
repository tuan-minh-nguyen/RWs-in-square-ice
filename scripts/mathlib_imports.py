#!/usr/bin/env python3
"""List the actual Mathlib imports in tracked local Lean sources and audits."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
paths = subprocess.check_output(
    ["git", "ls-files", "-z", "--", "SquareIce.lean", "SquareIce",
     "Carleson", "PicksTheorem", "tests/square_ice"], cwd=ROOT
).decode().split("\0")
pattern = re.compile(
    r"^\s*(?:(?:public|meta)\s+)*import\s+(Mathlib(?:\.[A-Za-z0-9_']+)*)\b",
    re.MULTILINE,
)
modules = set()
for path in paths:
    if path.endswith(".lean"):
        modules.update(pattern.findall((ROOT / path).read_text(encoding="utf-8")))
if not modules:
    raise SystemExit("No Mathlib imports found; check the source inventory.")
# The umbrella import already includes all Mathlib modules. Retain it only
# when it is actually present in the tracked source.
for module in (["Mathlib"] if "Mathlib" in modules else sorted(modules)):
    print(module)
