#!/usr/bin/env python3
"""Incremental parallel build in dependency order, using the serial builder's cache keys."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from square_ice_build_executor import Executor, Job, RunnerError, BuildError, BuildLock, JsonState
from square_ice_module_artifacts import (
    complete_artifacts, companion_paths, generate_module_setup, is_module_source,
)

STATE_VERSION = 1
IMPORT = re.compile(
    r"^\s*(?:public\s+)?import\s+"
    r"((?:SquareIce|Carleson|PicksTheorem)(?:\.[A-Za-z0-9_\']+)*)", re.MULTILINE)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def discover(root):
    source_roots = (root / "SquareIce", root / "Carleson", root / "PicksTheorem")
    files = sorted(p for source_root in source_roots for p in source_root.rglob("*.lean"))
    if (root / "SquareIce.lean").exists():
        files.append(root / "SquareIce.lean")
    by_module = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
    texts = {m: p.read_text() for m, p in by_module.items()}
    local = {m: tuple(IMPORT.findall(text)) for m, text in texts.items()}
    # Reject deleted imports even if their compiled objects survived in a cache.
    for module, deps in local.items():
        for dep in deps:
            if dep not in by_module:
                raise RuntimeError(f"{module}: missing local source for {dep}")
    for test in (root / "tests").glob("*.lean"):
        for dep in IMPORT.findall(test.read_text()):
            if dep not in by_module:
                raise RuntimeError(f"{test.name}: missing local source for {dep}")
    state, ordered = {}, []

    def visit(module):
        if module not in by_module or state.get(module) == 2:
            return
        if state.get(module) == 1:
            raise RuntimeError(f"import cycle at {module}")
        state[module] = 1
        for dep in local[module]:
            visit(dep)
        state[module] = 2
        ordered.append(module)

    for module in sorted(by_module):
        visit(module)
    return by_module, texts, local, ordered


def cluster_hashes(root, by_module, texts, local, ordered):
    source_hashes = {m: sha256(by_module[m].read_bytes()) for m in by_module}
    config_hashes = {name: sha256((root / name).read_bytes())
                     for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain")}
    config = sha256(json.dumps(
        {"version": STATE_VERSION, "configuration": config_hashes}, sort_keys=True).encode())
    hashes = {}
    def cluster(module):
        if module not in hashes:
            hashes[module] = sha256((
                config + source_hashes[module] +
                "".join(cluster(d) for d in sorted(local[module]))).encode())
        return hashes[module]
    for module in ordered:
        cluster(module)
    return hashes, config


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--memory-mib', type=int, default=14336)
    parser.add_argument('--dry-run', action='store_true')
    args = parser.parse_args()
    if args.jobs < 1 or args.memory_mib < 1:
        parser.error("jobs and memory must be positive")
    root = args.root.resolve()
    out_root = root / '.lake/build/lib/lean'
    by_module, texts, local, ordered = discover(root)
    hashes, config = cluster_hashes(root, by_module, texts, local, ordered)
    state_path = out_root / 'square-ice-build-state.json'
    try:
        saved = json.loads(state_path.read_text())
        assert saved['format'] == 1 and saved['config'] == config
        previous = dict(saved['modules'])
    except (OSError, ValueError, KeyError, TypeError, AssertionError):
        previous = {}
    modular = {module: is_module_source(texts[module]) for module in ordered}
    fresh = []
    for module in ordered:
        out = out_root / by_module[module].relative_to(root).with_suffix('.olean')
        cached = (previous.get(module) == hashes[module] and
                  complete_artifacts(out, modular[module]))
        if not args.dry_run:
            print("cached" if cached else "lean", by_module[module].relative_to(root), flush=True)
        if not cached:
            fresh.append(module)
    fresh_set = set(fresh)
    if not fresh_set:
        print(f'All {len(ordered)} modules are already valid for this exact cache key.')
        return 0
    # Start the longest remaining import chains first.
    height = {m: 0 for m in fresh}
    for m in reversed(fresh):
        for dep in local[m]:
            if dep in fresh_set:
                height[dep] = max(height[dep], height[m] + 1)

    def admission_key(m):
        return (-height[m], m)

    jobs = {}
    for m in fresh:
        deps = tuple(d for d in local[m] if d in fresh_set)
        output = out_root / by_module[m].relative_to(root).with_suffix('.olean')
        jobs[m] = Job(m, output, deps, memory_mib=min(args.memory_mib, 7168))
    ready = sorted((m for m in fresh if not any(d in fresh_set for d in local[m])),
                   key=admission_key)
    mode = {'fresh': len(fresh), 'workers': args.jobs,
            'memory_budget_mib': args.memory_mib,
            'initial_ready': ready[:20]}
    print(json.dumps(mode, indent=2))
    if args.dry_run:
        return 0

    lean_env = os.environ.copy()
    lean_env['LEAN_PATH'] = os.pathsep.join(
        [str(out_root), *filter(None, [lean_env.get('LEAN_PATH', '')])])
    state = JsonState(state_path, {'format': 1, 'config': config, 'modules': previous})
    def runner(job, temporary):
        source = by_module[job.name]
        start = time.monotonic()
        print(f'START {job.name}', flush=True)
        setup = generate_module_setup(job.name, modular[job.name],
                                      out_root / ".module-setups")
        command = ['lean', '-o', str(temporary), str(source)]
        if setup is not None:
            command.extend(['--setup', str(setup), '--json'])
        try:
            proc = subprocess.run(command, cwd=root, env=lean_env,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        finally:
            if setup is not None:
                setup.unlink(missing_ok=True)
        log = proc.stdout
        if proc.returncode:
            raise RunnerError(f'{job.name}: Lean exited {proc.returncode}', log)
        print(f'DONE {job.name} {time.monotonic()-start:.3f}s', flush=True)
        return log
    with BuildLock(out_root / 'square-ice-parallel-build.lock'):
        try:
            def artifact_pairs(job, temporary):
                return tuple(zip(companion_paths(temporary, modular[job.name]),
                                 companion_paths(job.output, modular[job.name])))

            summary = Executor(jobs, runner, memory_budget_mib=args.memory_mib,
                               workers=args.jobs, admission_key=admission_key,
                               artifacts=artifact_pairs,
                               state_sink=lambda m: state.set_value('modules', m, hashes[m])).run()
        except BuildError as error:
            for name, log in error.summary.ordered_logs():
                if name in error.summary.failed:
                    if log:
                        print(f'--- {name} ---\n{log}', end='' if log.endswith('\n') else '\n')
                    print(f'--- failure detail {name} ---\n{error.summary.failed[name]}', file=sys.stderr)
            print(f'Parallel build failed ({len(error.summary.failed)} direct failures; '
                  f'{len(error.summary.skipped)} jobs not admitted; '
                  f'{len(error.summary.committed)} fresh commits).', file=sys.stderr)
            return 2
    for name, log in summary.ordered_logs():
        if log:
            print(f'--- {name} ---\n{log}', end='' if log.endswith('\n') else '\n')
    print(f'Built {len(ordered)} local SquareIce/Carleson/PicksTheorem modules '
          f'({len(summary.committed)} freshly elaborated, with {args.jobs} workers).')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
