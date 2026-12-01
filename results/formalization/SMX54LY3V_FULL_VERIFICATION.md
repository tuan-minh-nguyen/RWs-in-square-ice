# SMX54LY3V full integration verification

## Outcome and trust boundary

The eight reviewed packages are integrated and the complete current build and
registered audit suite pass. This is a green integration checkpoint for the
listed fragments. It is not a completion claim for O1, O2, O3, O4, QIP,
`MainMomentStatement` or `thm:main`.

Mathematical source commit: `3f43ead0b17509fb6e622d2c8325dcb55662acf6`.
Frozen dependency pin: Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
Immediate pre-gate GitHub fetches returned remote `main`
`40e4e3e0a4864861c85c0e4225175f1f7300ded0` and the O1--O3 branch
`dbaf4e798e0f6cfb4da4307843dfb51c5a751327`, both up to date.

## Integrated results

- O1 annulus/contact geometry: transverse coordinate bounds, clean indexed
  extraction in both orientations, a two-crossing assembly, concrete reverse
  clients and two scoped counterexamples. Contact existence, interlacing and
  probabilistic estimates are not proved.
- O2 forward finite-real-grid maximal second moment with completed bracket and
  unfinished drift, and backward fixed-time residual/bracket/current energy
  with a literal coordinate client. Neither is an uncountable-interval maximal
  theorem or a global O2 completion.
- O3 canonical means, covariance identities/transport/Cauchy--Schwarz,
  least-squares centering, conditional near/far estimates, and the crude far
  Young substitution `B=V` with its exact additional base-moment term. No
  covariance decay, changing-cell contraction or global O3 conclusion follows.
  Native second-moment clients retaining legacy E3 input are explicitly not
  counted as discharging corrected `CoherentE3Input` applicability.

There are 14 new canonical source modules and 9 new registered audits.
Across the new packages, dynamic verification covers 144 unique declarations:
75 explicit public declarations and 69 generated declarations. Per-package
hashes and retained hypotheses are in `SMX54LY3V_M3_INTEGRATION.md`,
`SMX54LY3V_M7_INTEGRATION.md`, `SMX54LY3V_M2_M6_M8_INTEGRATION.md`, and
`SMX54LY3V_M1_M4_M5_INTEGRATION.md`.

## Complete build

Command:

```
python3 scripts/build_square_ice_parallel.py \
  --root <absolute integration worktree> --jobs 2 --memory-mib 14336
```

Result: exit 0; **all 1935 modules valid for the exact cache key**. The run
was cache-assisted and took 0.36 seconds. It is not described as a cold build.
Log: `BUILD_SMX54LY3V_FULL_HLFET.log`.

A preceding 0.05-second tooling invocation failed before elaboration because a
relative `--root` was used after changing into that same root. The preserved
log is `BUILD_SMX54LY3V_FULL_HLFET_FAILED_BAD_ROOT.log`; the corrected command
above used an absolute path. No Lean source error was involved.

## Complete registered audit suite

Command:

```
python3 scripts/verify_square_ice_additions_batched.py \
  --jobs 2 --batch-size 32 --reference-dir <read-only main6-reference>
```

Result: exit 0 in 21m12.40s.

- Verified **1214 audits** and scanned **1935 local Lean source files**.
- Only `propext`, `Classical.choice` and `Quot.sound` occur.
- 1026 safe audits ran in 33 bundles; 188 audits ran independently.
- There were 226 Lean invocations and zero bundle replays.
- 864 reference-covered recovered logs were byte-identical to the independent
  reference; five mismatches were repaired by independent replay.
- 350 audits without references were freshly checked.

The short receipt is `verification/run-SMX54LY3V-summary.log`; the complete
131,115,077-byte run log is preserved as
`verification/run-SMX54LY3V-full.log.xz`.

Thirteen other logs over 1 MB plus the full run log were compressed after their
raw SHA-256 was recorded. Every compressed artifact passed decompression and
hash equality. `SMX54LY3V_COMPRESSED_LOGS.sha256.tsv` records raw and compressed
hashes and byte counts. `SMX54LY3V_FULL_VERIFICATION.sha256` has one entry for
every registered audit, using its recovered `.log` or checked `.log.xz` artifact.

## Prior repairs and certificate validity

The old `O123_FORMALISATION_REPAIRS.sha256` had 46 matching and three superseded
entries. Current `CellLocalEnergyMoments` and `NativeO3LocalMoments` audits were
freshly elaborated during targeted integration and then included again in this
complete registry. No old hash was used to bypass current verification.

## Still open

The full same-model O1 sign/parent/protective geometry package, actual singular
nonperiodic O2 transference and `qlow8` assembly, changing-cell O3 statistics,
single-scale expectation/scalar absorption, short/wide/all scale iteration and
`qmom/qrate` remain open. Development-folder exact-signature comparison and
final removal are not complete. A cache-free final release audit, fresh
pre-push fetch, push to `main`, and final remote read-back have not been done.
