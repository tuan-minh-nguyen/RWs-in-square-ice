#!/usr/bin/env python3
"""Compile SquareIce and its vendored dependencies with installed Lean/Mathlib."""
from pathlib import Path
import os
import re
import subprocess
import sys

if sys.argv[1:] not in ([], ["--incremental"]):
    raise SystemExit("usage: build_square_ice.py [--incremental]")
incremental = sys.argv[1:] == ["--incremental"]

root = Path(__file__).resolve().parent.parent
source_roots = (root / "SquareIce", root / "Carleson", root / "JordanPick")
out_root = root / ".lake/build/lib/lean"
files = sorted(p for source_root in source_roots for p in source_root.rglob("*.lean"))
if (root / "SquareIce.lean").exists():
    files.append(root / "SquareIce.lean")
by_module = {
    ".".join(p.relative_to(root).with_suffix("").parts): p for p in files
}
pattern = re.compile(r"^\s*(?:public\s+)?import\s+((?:SquareIce|Carleson|JordanPick)(?:\.[A-Za-z0-9_']+)*)", re.MULTILINE)
state = {}
ordered = []

def visit(module):
    if module not in by_module or state.get(module) == 2:
        return
    if state.get(module) == 1:
        raise RuntimeError(f"import cycle at {module}")
    state[module] = 1
    path = by_module[module]
    for dep in pattern.findall(path.read_text()):
        visit(dep)
    state[module] = 2
    ordered.append(module)

for module in sorted(by_module):
    visit(module)

env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(
    [str(out_root), *filter(None, [env.get("LEAN_PATH", "")])]
)
for module in ordered:
    src = by_module[module]
    out = out_root / src.relative_to(root).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    if (incremental and out.is_file() and out.stat().st_size > 0
            and out.stat().st_mtime >= src.stat().st_mtime):
        print(f"cached {src.relative_to(root)}", flush=True)
        continue
    print(f"lean {src.relative_to(root)}", flush=True)
    subprocess.run(
        ["lean", "-o", str(out), str(src)], cwd=root, env=env, check=True
    )
suffix = " (using the verified local cache where eligible)" if incremental else ""
print(f"Built {len(ordered)} local SquareIce/Carleson/JordanPick modules{suffix}.")
