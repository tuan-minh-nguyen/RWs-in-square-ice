# SMX5EUSZ9 fourth-wave full verification

## Outcome and boundary

The complete checkpoint integrating `SMX5EHLFS` and the first three reviewed
`SMX5EUSZ9` packages passes the full current build and audit registry. This is
a green gate for the bounded modules listed in the integration notes; it does
not prove full O1/O2/O3, O4, QIP, `MainMomentStatement` or `thm:main`.

Source commit tested: `211129c9c14fc6012579b5658c08d46dbd41e94b`.
Frozen dependency pins: Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The source worktree was clean before the gate, including the independently
reviewed source and targeted evidence.

## Complete build

Command:

```text
python3 scripts/build_square_ice_parallel.py
  --root <absolute o123-fourth-integration path> --jobs 2 --memory-mib 14336
```

The dependency-aware exact-cache build passed with **1,966 modules already
valid for the exact cache key** (`BUILD_SMX5EUSZ9_FULL_HLFET.log`). It is not a
cold or empty-cache build. Every accepted new module was freshly elaborated
in its independent member review, and again in the canonical targeted build
recorded by `BUILD_SMX5EUSZ9_M3_M4_M8.log` before this exact-cache full gate.

## Complete registered audit suite

Command:

```text
python3 scripts/verify_square_ice_additions_batched.py
  --jobs 2 --batch-size 32
  --reference-dir <absolute main6-reference verification directory>
```

The registry exited 0 in **22m53.90s**, with 246 Lean invocations including
replay fallbacks. It verified **1,234 audits** and scanned **1,966 local Lean
source files**. Only `propext`, `Classical.choice` and `Quot.sound` occur in
audited declarations, and no placeholder was found.

- 1,026 safe audits ran in 33 bundles; 208 ran independently; no bundles
  required fallback.
- All 864 reference-covered recovered logs matched the independently stored
  reference after the required independent replay of five mismatches.
- The other 370 registered audits were freshly elaborated without a reference
  comparison, including all three newly registered fourth-wave audits.
- The earlier selected three-audit run covered 1,234 registered names but only
  actually executed the three new ones. This final run executed the complete
  1,234-audit registry, so those figures must not be conflated.

The 1.7-MiB full compressed log is
`verification/run-SMX5EUSZ9-full.log.xz`; its raw decompressed SHA-256 is
`e8135a715035b7e88ba46eb7f953dacaf3e04193a9bbac488dc2b774f66da335`, recorded
in `run-SMX5EUSZ9-full.sha256`. The concise receipt is
`run-SMX5EUSZ9-summary.log`. `SMX5EUSZ9_COMPRESSED_LOGS.tsv` records the raw
and compressed bytes/hashes for every newly generated large audit log already
having a prior compressed artifact; each decompressed copy matched byte-for-
byte before its newly generated duplicate was discarded. No pre-existing
compressed artifact was overwritten.

`SMX5EUSZ9_FULL_VERIFICATION.sha256` has one entry for every registered audit,
using its raw log or verified compressed log. Every covered log exists, and
1,234/1,234 registry entries are present exactly once.

## Scope of the three newly integrated packages

- Two residual-retaining deterministic joined-cell Moser bounds, preserving
  128, b, the residual factor two and 2^16. They are conditional on the common
  all-power joined-generator source equation and are not the physical Moser
  maximum theorem.
- Exact native fourth-energy and weighted-extension fourth moments under
  corrected `CoherentE3Input`, with both shared-edge half weights retained.
  They give a conditional `C*area*s^4` and square-cell `C*r^2*s^8` envelope,
  not the full current moments/qrate/qcur sequence.
- Literal zero-mass B2A2 reversed-conjugate adjoint and raw strong-(2,2)
  duality using the canonical Hilbert basis, without a summability premise.
  No phase action, mass limit or augmented-action/general-p theorem follows.

The late separately reviewed M1/M5/M7 mixed product, separated-cylinder and
colour/arrow locality packages are not in this 1,966/1,234 checkpoint and are
not counted here. Two run directions ended without solutions. The external
Jordan/parent assembly, original-law reflected path, regularized-band qtail,
genuine far covariance, untruncated phase multiplier, and changing-cell scale
recursion remain open. Development preservation is retained; no cache-free
final release or main-branch advance is asserted.
