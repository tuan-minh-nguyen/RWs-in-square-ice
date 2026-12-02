# SMX69KYCQ eight-package full verification

Verified mathematical source:
`2757a41c42844bf4e8b9520356a47610ef5af99e`, a descendant of published `main`
`9748e354be2cce381a4a22139f9308f511c2dd96`.

The evidence commit containing this record changes no Lean source, audit
source, verifier registration, dependency pin or manuscript. The exact bounded
package scopes are in `SMX69KYCQ_M5_INTEGRATION.md`,
`SMX69KYCQ_M3_INTEGRATION.md`, `SMX69KYCQ_M8_INTEGRATION.md`,
`SMX69KYCQ_M6_INTEGRATION.md`, `SMX69KYCQ_M7_INTEGRATION.md`,
`SMX69KYCQ_M2_INTEGRATION.md`, `SMX69KYCQ_M1_INTEGRATION.md`, and
`SMX69KYCQ_M4_INTEGRATION.md`.
Eight accepted packages contribute **17 modules and eight dynamic registered
audits**. This does not complete O1--O3, QIP, `MainMomentStatement`, `thm:main`
or the manuscript.

## Complete gate

`BUILD_SMX69KYCQ_FULL_HLFET.log` and
`verification/run-SMX69KYCQ-full.log.xz` record the gate at the mathematical
source above:

* **2,087 modules** are valid for exact dependency-aware cache keys;
* **1,307 unique registered audits** executed and passed, scanning every local
  Lean source;
* **319 Lean invocations**, including reference-repair replays;
* 1,026 safe audits in 33 bundles and 281 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 443 additional freshly executed audits without supplied references;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* audit runtime **29m36.22s**, two workers, 14,336 MiB memory budget and
  maximum resident set 7,901,396 KiB;
* no Lean source, audit source, registration or pin changed during the gate.

The full build log explicitly says all 2,087 modules were already valid for
the exact dependency cache key after their individually checked targeted
builds. This is **cache-assisted, not cold/cache-free**. Every accepted package
also had an independently rerun native warning-fatal reproducer, exact
base/pin/source checks, correct swarm lock, fail-closed scanner tests,
assigned-BASE aggregate compatibility, and a complete dynamic compiler-attributed
inventory with full available @ signatures where available and individual
axiom checks for every entry. Metadata-only entries were retained, not
filtered out, before those inventories were registered.

`SMX69KYCQ_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,307** entries.
`verification/SMX69KYCQ-sha256-check.log` retains the output.

### Full-log archive and integrity

| Field | Value |
|---|---|
| Raw path before archiving | `verification/run-SMX69KYCQ-full.log` |
| Raw bytes / lines | 190,523,757 / 2,500,474 |
| Raw SHA-256 | `34d60d9d802f581d877ec19aa1ae0f5db4e661c3a0507b853882ac8a0271ca29` |
| Compressed path | `verification/run-SMX69KYCQ-full.log.xz` |
| Compressed bytes | 2,079,108 |
| Compressed SHA-256 | `9f61e11720b27a8d7697e2d2f134fa839033d90ee6f256191cb6a68a7f3960d0` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX69KYCQ-full.sha256` and
`verification/run-SMX69KYCQ-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib remains
`0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain` and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
and `13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Verified mechanisms and their precise limits

1. **Positive protected mass.** At the explicitly normalized cap
   `sqrt(4*C)`, strict-circuit scale admissibility
   `2*(r/R)^β≤1/2` gives actual protected event mass at least `1/4`, with the
   unchanged native recursion and source-uniform `Cs`. The old coarse/error,
   other scale conditions and source/geometric interfaces remain hypotheses.
   This is not unconditional protection or entire O3 statistics.
2. **Nested 44-level family transport.** An actual negative odd-index circuit
   in an `IntermediateLevelCircuitFamily` is included in the planar negative
   witness event, and its count transports to literal both-zero negative
   circuit mass on the full exterior fibre. The concrete nested 44-diamond
   client is geometric nonvacuity only. High-height statistics, recentering,
   common small/large constant and full (330)/(331) remain open.
3. **Mass-scaled scalar correctors.** On every actual augmented model,
   both `sqrt(μ_n)`-scaled literal scalar correctors admit strong physical L2
   zero limits for every positive mass sequence tending to zero. The proof
   handles exact zero Dirichlet numerators and reflected Fourier reconstruction.
   This is neither unscaled convergence nor operator-norm/mass-zero-summable
   transference, and does not contradict the nonzero raw gradient matrix.
4. **Original exact count masses.** The actual rate-two Poisson count mass
   refines the earlier annealed bound to
   `18*A + ofReal((4-3*exp(-2*T))*D)` for `D=(4*B*T)^2`, with a separate
   positive-count exact-mass form. The bracket coefficient is still 18, not
   sharp 8, and quenched `hpositive` and literal `hback` remain open.
5. **Native fair-`celstart`.** The corrected native response estimate is used
   at one old fair-scale datum in both phases and summed over the finite
   phase/offset family to prove the actual `hinitial` for the changing-cell
   recursion. The initial-cell specialization `N0=M*k` produces defect and
   exact scale bounds. `hOuter`, `hρθ`, the recursion statistics and other
   changing-cell estimates remain conditions, not completed celshort/celwide/
   celall.
6. **A genuine rank-selection obstruction.** An actual normalized full-plane
   configuration contains a backtracking first right-contact path at height
   42. Mandatory unit-step levels and four distinct exponential weights prove
   that every path ending there loses to the displayed short path under
   `verticalAreaRank`. Consequently no vertical-rank minimizer, under any
   choice of minimum, is a highest right-contact path. This does not refute
   DKKLM's geometric highest-path existence. The genuine planar above-region
   and exterior-stable path is still missing.
7. **A real planar exterior interface for every bounded odd component.** An
   explicit finite closed odd-diamond cover and unbounded east ray at a
   rightmost face produce an exterior-interface seed with actual outside face
   and literal planar external edge. A conditional theorem keeps its sole
   `hwU` requirement. Finite-event measurability and nonzero component potential
   clients follow. Reverse inclusion/exhaustion/order, degree-four face
   pairing, Jordan nesting/sign reversal, whole-circuit potential
   reconstruction and circuit-valued selection remain open.
8. **Coherent changing-cell moments.** Coherent factorial face moments,
   face-maximum, two-potential and current-square moment bounds are proved
   directly under the corrected sign law and consumed on the same
   `CommonDyadicExteriorRealization` with a nondegenerate two-by-two client.
   Exterior `X`, its DKKLM interface, `hcross`, `P` and all other statistical
   hypotheses stay explicit. Parents, full global cell contraction and the
   principal theorem are not thereby proved.

The solved `smx69kycq` board records only these eight bounded accepted
packages. Whole exterior parents and nesting, true highest/protective paths,
the remaining high-height statistics and their normalized join, changing-cell
statistical program, sharp backward sharp backward bounds, other physical
multipliers, common predictable brackets, tightness/FCLT, `qip`,
`MainMomentStatement` and `thm:main` remain unproved.

No hidden axiom, foreign OLean, obsolete unrestricted legacy E3 substitution,
dependency update or suspended O4 worktree edit is used. One terminal-newline
formatting normalization on the backward and exterior source modules was
rebuilt before inclusion, leaving their statements unchanged. GitHub-hosted
CI is separate from this local gate and is not asserted here.
