#!/usr/bin/env python3
"""Incremental HLFET build using the tested dependency-aware executor.

The cache predicate, source hashes and state schema match build_square_ice.py.
Outputs are private until atomically committed. Historical durations affect
only admission, never correctness. Run without --dry-run only when no other
builder or audit process can write the project's artifacts.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import statistics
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
    local = {m: tuple(d for d in IMPORT.findall(texts[m]) if d in by_module)
             for m in by_module}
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


def ranks(nodes, dependencies, consumers, durations, ordered):
    """Weighted bottom levels (HLFET) and unweighted heights."""
    bottom, height = {}, {}
    for module in reversed(ordered):
        if module not in nodes:
            continue
        next_nodes = [d for d in consumers[module] if d in nodes]
        bottom[module] = durations[module] + max(
            (bottom[d] for d in next_nodes), default=0.0)
        height[module] = 1 + max((height[d] for d in next_nodes), default=-1)
    return bottom, height


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--memory-mib', type=int, default=14336)
    parser.add_argument('--plan', type=Path,
                        help='read-only analyze_dag report; source of measured durations')
    parser.add_argument('--dry-run', action='store_true')
    parser.add_argument('--heavy-seconds', type=float, default=8.0)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.plan is None:
        args.plan = root / 'results/formalization/BUILD_MODULE_DURATIONS.json'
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
        if args.dry_run is False:
            print(('cached' if module not in fresh and complete_artifacts(out, modular[module])
                   and previous.get(module) == hashes[module] else 'lean'),
                  by_module[module].relative_to(root), flush=True)
        if (not complete_artifacts(out, modular[module]) or
                previous.get(module) != hashes[module]):
            fresh.append(module)
    fresh_set = set(fresh)
    if not fresh_set:
        print(f'All {len(ordered)} modules are already valid for this exact cache key.')
        return 0
    report = json.loads(args.plan.read_text())
    measured = {row['module']: row['seconds']
                for row in report.get('timeline', {}).get('samples', [])}
    typical = statistics.median(measured.values()) if measured else 2.0
    durations = {m: measured.get(m, typical) for m in fresh}
    consumers = {m: [] for m in ordered}
    for m in ordered:
        for d in local[m]:
            consumers[d].append(m)
    bottom, height = ranks(fresh_set, local, consumers, durations, ordered)
    index = {m: i for i, m in enumerate(ordered)}
    def admission_key(m):
        return (-bottom[m], -durations[m], index[m], m)
    jobs = {}
    for m in fresh:
        deps = tuple(d for d in local[m] if d in fresh_set)
        output = out_root / by_module[m].relative_to(root).with_suffix('.olean')
        # Unknown cost reserves the whole budget and runs alone, as required
        # by Executor. Two heavyweight unmeasured certificates must not share
        # a nominal two-worker reservation. Small measured tail cannot overlap
        # a certified-heavy job. This is a scheduling policy, not an RSS claim.
        memory = None if m not in measured or measured[m] >= args.heavy_seconds else 7168
        jobs[m] = Job(m, output, deps, memory_mib=memory)
    ready = sorted((m for m in fresh if not any(d in fresh_set for d in local[m])),
                   key=admission_key)
    mode = {'fresh': len(fresh), 'workers': args.jobs,
            'memory_budget_mib': args.memory_mib,
            'measured_durations': len(measured),
            'exclusive_heavy_jobs': sum(jobs[m].memory_mib is None for m in fresh),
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
          f'({len(summary.committed)} freshly elaborated, HLFET with {args.jobs} workers).')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
