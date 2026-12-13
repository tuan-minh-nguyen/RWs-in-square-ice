#!/usr/bin/env python3
"""Incremental parallel build in dependency order, using the serial builder's cache keys."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import time

from square_ice_build_executor import Executor, Job, RunnerError, BuildError, BuildLock, JsonState
from square_ice_module_artifacts import (
    LOCK, STATE, BuildCache, companion_paths, generate_module_setup,
    STATE_VERSION, cluster_hashes, discover, sha256,
)

__all__ = ["main", "STATE_VERSION", "cluster_hashes", "discover", "sha256"]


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
    with BuildLock(out_root / LOCK, read_only=args.dry_run):
        return build(args, root, out_root)


def build(args, root, out_root):
    cache = BuildCache(root)
    by_module, local, ordered = cache.files, cache.local, cache.ordered
    hashes, modular = cache.hashes, cache.modular
    previous = cache.matching(out_root)
    cache.prune(previous)
    fresh = [m for m in ordered if m not in previous]
    if not args.dry_run:
        for m in ordered:
            print("cached" if m in previous else "lean", by_module[m].relative_to(root), flush=True)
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
        output = out_root / cache.paths[m]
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
    state = JsonState(out_root / STATE, cache.payload(previous))
    state.save()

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

    def artifact_pairs(job, temporary):
        return tuple(zip(companion_paths(temporary, modular[job.name]),
                         companion_paths(job.output, modular[job.name])))

    try:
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
