# SMX5VUA7L eight-package full verification

Verified mathematical source:
`7929ed840b0c6d44ee8617de95b0f8967923ec5a`, a descendant of the published
`main` revision `e668f0fb1d7646d3c1948b6c5b57d58fb1a97f7b`.

This record commits verification receipts and documentation only. It changes
no Lean source, audit source, verifier registration or dependency pin. The
module-by-module mathematical scope is in
[SMX5VUA7L_INTEGRATION.md](SMX5VUA7L_INTEGRATION.md). The eight independently
reproduced packages do not complete O1--O3, QIP, `MainMomentStatement`,
`thm:main`, or the manuscript.

## Complete gate

`BUILD_SMX5VUA7L_FULL_HLFET.log` and
`verification/run-SMX5VUA7L-full.log.xz` record the gate at the source revision
above:

* **2,012 modules** valid for exact dependency-aware cache keys;
* **1,275 audits** executed and passed, scanning all 2,012 local Lean sources;
* **287 Lean invocations**, including reference replays;
* 1,026 safe audits in 33 bundles and 249 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  replays repaired mismatches;
* 411 additional fresh audits;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* verification runtime **27m19.88s**, two workers, maximum resident set about
  7.64 GiB;
* no tracked source or evidence drift during the gate.

The build reused matching exact cache keys and is **not** a cold/cache-free
release. All ten new modules also had independent fresh native elaboration and
canonical targeted audits; the targeted build freshly emitted those ten modules
and the umbrella. See `BUILD_SMX5VUA7L_TARGETED_BUILD.log`,
`O123_SMX5VUA7L_TARGETED.log`, and the eight coordinator replay logs.

`SMX5VUA7L_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,275** entries;
`verification/SMX5VUA7L-sha256-check.log` retains that output.

### Full-log archive and receipts

| Field | Value |
|---|---|
| Raw path before archiving | `verification/run-SMX5VUA7L-full.log` |
| Raw bytes / lines | 160,022,830 / 2,111,675 |
| Raw SHA-256 | `1f638eca1b16325016923bea166fe37e9603bee4c1a2b3f60acb6916a6620eb3` |
| Compressed path | `verification/run-SMX5VUA7L-full.log.xz` |
| Compressed bytes | 1,902,860 |
| Compressed SHA-256 | `af111a12f384516983310ca8addeb5249c7bd2d42e4890597518c64428376bec` |
| Build-log SHA-256 | `282b935bbc19c906b263de47b973b5c2dbbcc31671bc6155bc4e692d0f34a4cb` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX5VUA7L-full.sha256` and
`verification/run-SMX5VUA7L-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain`, and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`, and
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Mathematical boundary and next priority

The new results are bounded mechanisms, not the remaining probabilistic or
analytic inputs:

1. **O1:** the common AE package does not itself prove native-flip E3,
   parents/radius, or sector positivity. Crossing measurability manipulates an
   existing rectangle-tail input rather than proving it. Monotone highest-path
   stability does not cover backtracking DKKLM paths. The signed open finite-
   energy lower bound does not prove DKKLM (330)/(331), uniform opening mass,
   both windings, or high-height circuits. The common-law changing-band client
   still assumes a positive eventual flat-sector floor. A same-model
   simultaneous E1/E3/E4/E5 realization, general highest/protective paths,
   volume-uniform protective mass, and radius laws remain open.
2. **O2:** the positive-mass off-diagonal Mikhlin result concerns symbol
   derivatives only. The mass-zero spectral result is strong convergence on one
   nonperiodic vector, including native finite-negation-symmetric-support
   clients, not operator-norm convergence, general infinite-support spectral
   theory, or a canonical global mass-zero operator. The actual vector/matrix
   `eq:mul1`/`mul2`/`mul3` consumers, physical Lp norms, and exact augmented
   action remain open.
3. **O3:** the flat-star singleton fibre and positive-count reversed-cell
   estimates do not provide changing-cell/Moser statistics,
   celiso/celshort/celwide/celall, or their scale-uniform probabilistic
   realization. Sharp positive-count `hpositive` and unconditional `hback`
   remain open.
4. Predictable brackets, tightness/FCLT, full physical small-mass response,
   QIP, `MainMomentStatement`, and `thm:main` remain unproved.

No legacy unrestricted E3 input, hidden axiom, foreign OLean, dependency
upgrade, or suspended O4 worktree edit is used. In particular, this gate is not
evidence that the manuscript or O1--O3 is complete.
