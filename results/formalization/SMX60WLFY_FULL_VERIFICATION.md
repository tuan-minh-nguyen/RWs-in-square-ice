# SMX60WLFY eight-package full verification

Verified mathematical source:
`94cab329b8b18ed04eb4988c16ece681d2474094`, a descendant of published `main`
revision `b6865769841311b17186aa48e6a68d88c2423ce2`.

This record adds verification receipts and documentation only. It changes no
Lean source, audit source, verifier registration or dependency pin. The exact
bounded package scopes are in `SMX60WLFY_M1_INTEGRATION.md`,
`SMX60WLFY_M2_M8_INTEGRATION.md`, `SMX60WLFY_M3_INTEGRATION.md`,
`SMX60WLFY_M4_INTEGRATION.md`, `SMX60WLFY_M5_INTEGRATION.md`,
`SMX60WLFY_M6_INTEGRATION.md`, and `SMX60WLFY_M7_INTEGRATION.md`. Eight accepted
packages contribute **24 modules and nine dynamic audits**. They do not complete
O1--O3, QIP, `MainMomentStatement`, `thm:main`, or the manuscript.

## Complete gate

`BUILD_SMX60WLFY_FULL_HLFET.log` and
`verification/run-SMX60WLFY-full.log.xz` record the gate at the source above:

* **2,052 modules** valid for exact dependency-aware cache keys;
* **1,291 unique registered audits** executed and passed, scanning every local
  Lean source;
* **303 Lean invocations**, including independent reference replays;
* 1,026 safe audits in 33 bundles and 265 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 427 additional fresh audits;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* verification runtime **30m32.28s**, two workers, maximum resident set about
  7.58 GiB;
* no tracked source or evidence drift during the gate.

The build reused matching exact cache keys and is **not** a cold/cache-free
release. Every accepted package also had independently rerun native warning-
fatal elaboration, protected input/pin hashes, forbidden scans, complete dynamic
signature/axiom inventories and assigned-base aggregate compatibility checks
before integration. Any verification defects found in review were repaired
and independently rerun before acceptance.

`SMX60WLFY_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,291** entries;
`verification/SMX60WLFY-sha256-check.log` retains the output.

### Full-log archive and receipts

| Field | Value |
|---|---|
| Raw path before archiving | `verification/run-SMX60WLFY-full.log` |
| Raw bytes / lines | 176,753,713 / 2,329,253 |
| Raw SHA-256 | `5271f215bda53bcd3989bacaaa5745cbaffb1c95b62db3f759616f850c8a0582` |
| Compressed path | `verification/run-SMX60WLFY-full.log.xz` |
| Compressed bytes | 2,005,948 |
| Compressed SHA-256 | `f52c22b662909afa434860100fa203e81429ff9954e5e6ce555bbfc4e549c514` |
| Build-log SHA-256 | `0c0cbe29aa3be03de4a77892caf977af027e378a56c03a79403d7aabc8047c15` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX60WLFY-full.sha256` and
`verification/run-SMX60WLFY-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain`, and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`, and
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## New verified mechanisms and precise limits

1. **Global O2 spectral construction.** Hermitian/Fejér-Schur covariance
   regularization and equal-mass weak-* compactness yield a finite spectral
   measure for every positive-definite lattice covariance. Every actual phaseH
   observable has such a measure without finite covariance support, and global
   B2A2 southwest/north strong operators result. Interleaving proves those
   operators independent of the positive mass approximation. This is strong
   vectorwise physical L2 convergence, with faceScale norms and exact augmented
   translation, not operator-norm convergence or a summable mass-zero kernel.
2. **Full physical mass-zero eq:mul3.** Exact signed/translated reassembly of
   the strong forward projection constructs all four face components, including
   off-diagonal entries. For each finite `1 < p` and a single source with `hf2`
   and `hfp`, physical Euclidean face-length Lp difference norms are bounded by
   `4*C_p` times the literal nearest-neighbour seminorm, on the same law and
   representative. This is a projected consumer, not mass-zero scalar eq:mul2,
   all-CCW transfer or every augmented matrix entry.
3. **Exterior geometry.** Rightmost bounded-component exterior seeds have zero
   even potential and exact nonzero exterior sign; their rooted certificates
   are finite-record measurable. Closed odd diamonds give exact discrete/planar
   component equivalence at odd faces. Closure forces one northeast side and
   exterior closure excludes both, so the northeast planar external edge lies
   in the actual dual-interface graph. A whole exterior circuit, arbitrary-
   orientation transport, parent nesting/sign reversal, E4/E5 and a common-law
   realization of those facts are still missing.
4. **Backtracking termination.** The box-cardinality exponential vertical
   profile strictly decreases under every separated upper-contact replacement,
   even with unequal arc lengths, and selects a terminal crossing over the full
   self-avoiding catalogue. This is not yet Jordan below-region decomposition,
   below-path exterior stability, every DKKLM-highest formulation or adaptive
   protective counting.
5. **Projected negative circuits.** Complete signed-fibre spin-lower finite
   energy removes the previous negative-spin positivity premise for a fixed
   negative open circuit. The constant depends on residue and edge counts.
   Spin lowering is not shown to preserve zero winding, and high/low
   intermediate levels, both-zero transport and scale-uniform positive-reveal-
   only DKKLM (330)/(331) remain open.
6. **Changing windows.** Active rooted-shell energy at least one plus the
   actual radius tail gives `1−2·32^β(2^N)^(−β)` below every initial dyadic
   window's normalized second-moment budget, hence an explicit levelwise
   eventually positive bound. This is not level-zero/all-fixed-level positivity
   or the literal flat-sector floor; the protective P premise remains external.
7. **Changing-cell recursion and reversal.** The changing-cutoff fine/coarse
   bounds are derived from old bounds and exact residuals; protected tiles use
   one common possibly nonzero interval center. Old coarse bounds, new herror,
   scale admissibility and protective probability remain. The annealed
   completed-arrival maximum uses exact common-prefix law reversal and full-
   fibre adjoint Doob before positive-count restriction. Quenched hpositive,
   original real-interval hback, the stopped bracket, unfinished ages,
   celwide/celall and full changing-cell statistics remain open.
8. Predictable brackets, tightness/FCLT, full physical small-mass response,
   QIP, `MainMomentStatement` and `thm:main` remain unproved.

No hidden axiom, foreign OLean, weakened intended model, legacy unrestricted
E3 input, dependency update or suspended O4 worktree edit is used. A solved
swarm board reports only the eight accepted bounded packages, not mathematical
completion of the whole formalisation.
