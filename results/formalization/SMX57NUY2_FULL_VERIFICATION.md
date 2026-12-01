# SMX57NUY2 complete integration verification

## Result

The seven accepted SMX57NUY2 packages are integrated with 13 new source
modules and 7 registered audits. Mathematical source commit:
`1070c9c05c1ddc1a2f68fed93d0d2cde6fb03a17`.
The branch contains 1948 local module sources and 1221 unique registered
audits and has passed both coordinator-wide checks.

This is a green integration checkpoint for the listed fragments. It is not
completion of O1/O2/O3, O4, QIP, `MainMomentStatement` or `thm:main`.

## Build

Freshly fetched remote `main` remained
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`; the O1--O3 branch was
`a6f44758e36df3fe0ba772532d849952ec43311d` before this new integration.

The documented two-worker command was run with the absolute coordinator
worktree as `--root` and `--jobs 2 --memory-mib 14336`. It exited 0 and all
1948 modules were valid for the exact cache key. This was cache-assisted, not
a cold build. See `BUILD_SMX57NUY2_FULL_HLFET.log`.

## Full registry

The complete batched verifier used `--jobs 2 --batch-size 32` and the read-only
main6 reference directory. It exited 0 in **21m50.73s**:

- **1221 verified audits, 1948 scanned Lean source files**;
- only `propext`, `Classical.choice` and `Quot.sound`;
- 1026 safe audits in 33 bundles, 195 audits independently;
- 233 Lean invocations and no bundle replays;
- 864 reference-covered logs byte-identical, with five mismatches repaired by
  independent replay;
- 357 further audits freshly checked.

The complete 137,142,942-byte log is
`verification/run-SMX57NUY2-full.log.xz`; a short receipt is
`verification/run-SMX57NUY2-summary.log`.
`SMX57NUY2_COMPRESSED_LOGS.tsv` records raw/compressed hashes for 14 large logs,
all checked by decompression. `SMX57NUY2_FULL_VERIFICATION.sha256` records one
raw or compressed evidence artifact for every registered audit.

## Mathematical boundary

The accepted results establish corrected coherent second moments, forward
uncountable-interval maximal control, a backward path-regularity obstruction,
fixed-horizon qlow8 occupation bounds, nested Poincare estimates, conditional
normalized contraction and whole-region protective second moments. Their exact
remaining hypotheses are recorded in `SMX57NUY2_INTEGRATION.md`.

Still open: actual external circuit/parent geometry; backward maximal process
and bracket transport; qequ/qtail decomposition and intended scale sequence;
flattened fine-partition weakening and probabilistic changing-cell
instantiation; small far covariance; actual common-model phase transport and
rough response; development-directory cleanup, final cache-free release gate,
push to `main` and remote read-back.
