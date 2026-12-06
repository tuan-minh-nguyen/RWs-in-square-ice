#!/usr/bin/env python3
"""Compile SquareIce and its vendored dependencies with installed Lean/Mathlib."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

from square_ice_build_executor import BuildLock
from square_ice_module_artifacts import (
    artifact_paths, complete_artifacts, generate_module_setup, is_module_source,
)

if sys.argv[1:] not in ([], ["--incremental"]):
    raise SystemExit("usage: build_square_ice.py [--incremental]")
incremental = sys.argv[1:] == ["--incremental"]

BUILD_STATE_VERSION = 1
root = Path(__file__).resolve().parent.parent
source_roots = (root / "SquareIce", root / "Carleson", root / "PicksTheorem")
out_root = root / ".lake/build/lib/lean"
files = sorted(p for source_root in source_roots for p in source_root.rglob("*.lean"))
if (root / "SquareIce.lean").exists():
    files.append(root / "SquareIce.lean")
modular_sources = {path: is_module_source(path.read_text()) for path in (
    *(path for source_root in source_roots for path in source_root.rglob("*.lean")),
    *(tuple(p for p in (root / "SquareIce.lean",) if p.exists())),)}

by_module = {
    ".".join(p.relative_to(root).with_suffix("").parts): p for p in files
}
pattern = re.compile(r"^\s*(?:public\s+)?import\s+((?:SquareIce|Carleson|PicksTheorem)(?:\.[A-Za-z0-9_']+)*)", re.MULTILINE)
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


def sha256(data):
    return hashlib.sha256(data).hexdigest()


source_hashes = {module: sha256(path.read_bytes()) for module, path in by_module.items()}
local_imports = {
    module: tuple(dep for dep in pattern.findall(by_module[module].read_text()) if dep in by_module)
    for module in by_module
}
config_hashes = {
    name: sha256((root / name).read_bytes())
    for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain")
}
config_digest = sha256(json.dumps(
    {"version": BUILD_STATE_VERSION, "configuration": config_hashes},
    sort_keys=True).encode())
cluster_hashes = {}


def cluster_hash(module):
    """Hash the source and toolchain of the entire local dependency cluster.

    A timestamp on the module itself does not establish that an imported
    declaration still matches this module's compiled artifact.  Recursing over
    direct local imports makes any changed transitive source invalidate every
    dependent artifact, regardless of timestamps.
    """
    if module not in cluster_hashes:
        cluster_hashes[module] = sha256(
            (config_digest + source_hashes[module] +
             "".join(cluster_hash(dep) for dep in sorted(local_imports[module]))).encode())
    return cluster_hashes[module]


with BuildLock(out_root / "square-ice-parallel-build.lock"):
    for module in ordered:
        cluster_hash(module)

    state_path = out_root / "square-ice-build-state.json"
    previous = {}
    if incremental:
        try:
            saved = json.loads(state_path.read_text())
            assert saved["format"] == BUILD_STATE_VERSION
            assert saved["config"] == config_digest
            assert isinstance(saved["modules"], dict)
            previous = saved["modules"]
        except (OSError, ValueError, KeyError, TypeError, AssertionError) as exc:
            print(f"Incremental state unavailable ({exc}); rebuilding local modules.", flush=True)


    def save_module(module):
        state_path.parent.mkdir(parents=True, exist_ok=True)
        previous[module] = cluster_hashes[module]
        payload = {"format": BUILD_STATE_VERSION, "config": config_digest,
                   "modules": previous}
        tmp = state_path.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(payload, sort_keys=True) + "\n")
        tmp.replace(state_path)


    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(
        [str(out_root), *filter(None, [env.get("LEAN_PATH", "")])]
    )
    for module in ordered:
        src = by_module[module]
        out = out_root / src.relative_to(root).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        modular = modular_sources[src]
        if (incremental and complete_artifacts(out, modular)
                and previous.get(module) == cluster_hashes[module]):
            print(f"cached {src.relative_to(root)}", flush=True)
            continue
        print(f"lean {src.relative_to(root)}", flush=True)
        setup = generate_module_setup(module, modular, out_root / ".module-setups")
        command = ["lean", "-o", str(out), str(src)]
        if setup is not None:
            command.extend(["--setup", str(setup), "--json"])
        try:
            subprocess.run(command, cwd=root, env=env, check=True)
            if not complete_artifacts(out, modular):
                raise RuntimeError(f"incomplete modular artifact set for {module}")
        except BaseException:
            for artifact in artifact_paths(out, modular):
                artifact.unlink(missing_ok=True)
            raise
        finally:
            if setup is not None:
                setup.unlink(missing_ok=True)
        save_module(module)
    suffix = " (using the verified local cache where eligible)" if incremental else ""
    print(f"Built {len(ordered)} local SquareIce/Carleson/PicksTheorem modules{suffix}.")
