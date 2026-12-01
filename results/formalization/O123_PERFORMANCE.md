# O1/O2/O3 elaboration and verification performance

## Scope

This note concerns only the isolated O1/O2/O3 worktree at
`.scratch/o123-current`, based on GitHub main `ef55e3e…`. O4 is suspended and
its source/artifact tree is not a build cache to overwrite. GitHub is fetched
before each swarm and before synchronization/integration, as required in
`O123_ACTIVE_DIRECTIVE.md`.

## Measured build behavior

Host: 4 logical CPUs, 15 GiB RAM, no swap, Lean 4.33.1 and the pinned Mathlib.

The old serial `scripts/build_square_ice.py --incremental` failed after
**22:56.93** on an unmerged upstream O3 proof. It used **133% CPU** and peaked
at **10,467,924 KiB RSS**. Two earlier foreground attempts also reached
artificial time limits and were not counted as full builds.

Using the existing dependency-aware HLFET builder with two workers instead:

```
python3 scripts/build_square_ice_parallel.py \
  --root .scratch/o123-current --jobs 2 --memory-mib 14336
```

gave, on its first measured segment before stopping at the next genuine proof
error, **6:41.28 wall time**, **241% CPU**, and **7,073,876 KiB peak RSS**.
A subsequent cached continuation segment took **50.27 seconds**, used **231%
CPU**, and peaked at **6,942,728 KiB**. These are segment measurements ending
at different proof errors, not two full identical benchmark builds; they show
improved utilization, not a guaranteed project-wide ratio.

The executor's **18 tests pass** in 1.052 seconds. It provides dependency-DAG
scheduling, atomic private output publication, a build lock, failure draining,
and source/transitive-configuration cache hashes. Unmeasured jobs conservatively
reserve 7 GiB, so a 12 GiB budget accidentally serializes them. The tested
14 GiB budget permits two light jobs while measured heavy jobs remain exclusive.
The reservation is a scheduling policy, not an RSS guarantee.

**The complete isolated baseline is not yet green.** Upstream proof failures
are being repaired without changing statements or increasing heartbeats.
Fresh commits in `square-ice-build-state.json` are valid for resumption, but are
not evidence of a complete build.

## Verification throughput

Current isolated registry: **1,167 unique audits**. Its tracked verification
logs cover 882 of them; the other 285 must still be freshly elaborated.

For the complete registry, use the safe batching/cross-check counterpart:

```
python3 scripts/verify_square_ice_additions_batched.py \
  --jobs 2 --batch-size 32 \
  --reference-dir <path-to-a-read-only-reference-log-directory>
```

The implementation allows only imports, options, balanced `#check` commands,
ordinary `#print`/`#print axioms`, and scope commands in shared processes.
Custom elaborators remain independent. A failed bundle or unexpected output
boundary falls back to the original independent files. Every reference-covered
log must be byte-identical after independent replay if necessary. New audits
and every local source scan remain mandatory. This reduces process/import
overhead; it does not relax proof checks.

For subsequent development-only repeats on the same tree, use
`verify_square_ice_additions_cached.py --jobs 2`. Its cache key includes the
audit source, complete local import closure, toolchain, manifest, LEAN_PATH,
and prior log bytes. Every cached report is reparsed for placeholders and
nonstandard axioms, and all local sources are rescanned. Use a private cache in
the O1/O2/O3 worktree, not the main/O4 cache. A full cache-free release check
still uses `verify_square_ice_additions.py`.

## Campaign rules adopted

- One coordinator-owned HLFET build writes the isolated baseline; members run
  targeted private overlays only, not competing full builds.
- Do not repeat a cold whole-project build for every candidate. Reuse exact
  source/closure hashes and make each new output a regular private artifact.
- Repair source/statement errors rather than increasing heartbeats. Profile a
  warm single-file elaboration before proof-body optimization and keep only
  measured wins with downstream validation.
- A stopped process, nonempty partial log, or a nonzero `BASE_BUILD_STATUS` is
  never reported as a green gate. Final acceptance requires a complete root
  build followed by the complete registered audit result.
