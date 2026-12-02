# SMX5YBU1Q seven-package full verification

Verified mathematical source:
`d3ef5e2120430ee9288d205b44d6df604e58ba42`, a descendant of published
`main` revision `52562fee8b2d6454569d028fb35c96d95601f6d1`.

This record adds verification receipts and documentation only. It changes no
Lean source, audit source, verifier registration or dependency pin. The exact
module-by-module scope is in [SMX5YBU1Q_INTEGRATION.md](SMX5YBU1Q_INTEGRATION.md),
[SMX5YBU1Q_M2_M5_INTEGRATION.md](SMX5YBU1Q_M2_M5_INTEGRATION.md), and
[SMX5YBU1Q_M7_INTEGRATION.md](SMX5YBU1Q_M7_INTEGRATION.md). Seven accepted
packages contribute 16 modules and seven dynamic audits. They do not complete
O1--O3, QIP, `MainMomentStatement`, `thm:main`, or the manuscript.

## Complete gate

`BUILD_SMX5YBU1Q_FULL_HLFET.log` and
`verification/run-SMX5YBU1Q-full.log.xz` record the gate at the source revision
above:

* **2,028 modules** valid for exact dependency-aware cache keys;
* **1,282 unique registered audits** executed and passed, scanning all 2,028
  local Lean sources;
* **294 Lean invocations**, including independent reference replays;
* 1,026 safe audits in 33 bundles and 256 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  replays repaired mismatches;
* 418 additional fresh audits;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* verification runtime **27m43.37s**, two workers, maximum resident set about
  7.63 GiB;
* no tracked source or evidence drift during the gate.

The build reused matching exact cache keys and is **not** a cold/cache-free
release. Every accepted package also had independent native warning-fatal
reproduction, forbidden-construct and pin/hash checks, canonical dynamic
signature/axiom inventories and current-root compatibility checks before
integration. The m2/m6 unrelated-cwd scan errors and m7 lock-path defect were
repaired and independently negative-tested or rechecked before acceptance.

`SMX5YBU1Q_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,282** entries;
`verification/SMX5YBU1Q-sha256-check.log` retains that output.

### Full-log archive and receipts

| Field | Value |
|---|---|
| Raw path before archiving | `verification/run-SMX5YBU1Q-full.log` |
| Raw bytes / lines | 162,114,146 / 2,138,540 |
| Raw SHA-256 | `8b3e8c380564c19aa70fd9b3c7e3074f8682068072fd9a7db2b9c044369b6a03` |
| Compressed path | `verification/run-SMX5YBU1Q-full.log.xz` |
| Compressed bytes | 1,923,580 |
| Compressed SHA-256 | `84214dfcfc3ed4bd08725dbe05f37bd02043aa00c07dfbda57f4920bfa845fbc` |
| Build-log SHA-256 | `923d6cc0b78921e092b6440e6b4ae868e72a992483c04e605d0dbd49827607bc` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX5YBU1Q-full.sha256` and
`verification/run-SMX5YBU1Q-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain`, and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`, and
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Mathematical boundary and remaining priorities

The accepted mechanisms are bounded dependencies, not the remaining
probabilistic or transference theorems:

1. **O1:** some actual dyadic level has positive native second moment under
   corrected CoherentE3Input and common hfinite, but this is not a uniform
   eventual flat-sector floor or all-scale positivity. Bounded-component dual
   cycles give signed circuits, and a certified external boundary has exact
   finite-record locality/measurability; arbitrary cycles may bound holes, and
   exterior selection, parent nesting and E4/E5/radius laws remain open.
   Backtracking upper-contact replacement is local only; global planar detour
   decomposition/termination, below-path stable exterior and adaptive protective
   counting are not supplied. The exterior finite-energy estimate and its
   literal both-zero transport still condition on `negativeSpinEvent`, so the
   uniform positive-reveal-only DKKLM (330)/(331) input remains open.
2. **O2:** the ordered B1A2 Mikhlin certificate now has a native two-row
   physical-L2 corrector-block consumer with operator norm at most two for every
   positive mass. This is not general Lp, CCW, mass-zero transfer or the whole
   vector/matrix augmented action. Direction m3 ended abandoned; its unreviewed
   Herglotz/Fejér development was not submitted or integrated, and the canonical
   global nonperiodic mass-zero operator and remaining literal consumers remain
   open.
3. **O3:** the common-limit package discharges corrected signs/symmetries and
   joins fair four-block celiso and stationary fourth moments on one law, but
   H/U/A/hK/hZ/hpaths/L and the scale-envelope premise remain. The actual
   cumulative nested dual-energy contraction discharges finite-range
   integrability/stationarity and common centring, while scale admissibility,
   good-event fine/coarse bounds and normalized coarse error remain premises.
   Genuine changing-cell contraction, celshort/celwide/celall, sharp hpositive,
   unconditional hback and full changing-cell statistics remain open.
4. Predictable brackets, tightness/FCLT, full physical small-mass response,
   QIP, `MainMomentStatement` and `thm:main` remain unproved.

No legacy unrestricted E3 input, hidden axiom, foreign OLean, dependency
upgrade, weakened intended model or suspended O4 worktree edit is used. The
solved swarm status reports only these seven accepted bounded packages, not
mathematical completion of the campaign's O1--O3 goals.
