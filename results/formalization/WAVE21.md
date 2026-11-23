# Wave 21: explicit multiplier bounds, cell energy, and adapted local laws

`thm:main` is not proved. Six additional accepted modules were checked in a complete integrated
rebuild. The full 182-module/87-audit pipeline passed; see `BUILD_182.log`.
Later modules and global checks are described in `WAVE22.md`.

## Literal massive multiplier estimates

- `Analysis/SecondFamilyUniformHeatKernel.lean` proves exact first-difference
  kernel identities for both literal second-family symbols
  `sqrt(μ) A_i/(μ+Λ)`. The coefficient calculation uses the negative Fourier
  character convention and the verified `MassiveWalkKernelIdentification`.
  Each kernel satisfies
  `∑' n, ‖periodicKernel2 (periodicSecondSymbol i μ) n‖ ≤ 8 sqrt π`
  uniformly for `μ > 0`, and the corresponding actual phase-augmented
  convolution operator has norm at most `8 sqrt π` for every `1 ≤ p ≤ ∞`.
- `Analysis/MassiveB2A1SecondDifference.lean` proves that the literal
  `periodicB2A1` kernel is the sum of two translated north/north second
  differences of `massiveWalkKernel`. It derives
  `∑' n, ‖periodicKernel2 (periodicB2A1 μ) n‖ ≤ 64 / μ`
  and the corresponding all-`Lp` operator and application bounds.

The first result is genuinely mass-uniform, but only for the two literal
second-family multiplier kernels. The second has a mass-dependent `64/μ`
constant. Neither identifies the square-ice fields `u_i`, proves all of
`lem:mult`, or proves small-mass response.

## Cell energy and dual residual

`Analysis/CellEnergyResidual.lean` proves the deterministic `celener` estimate
with constant one in the small-defect regime, its literal weighted-rectangle
specialization at datum `(p,s p)`, a horizontal zero-boundary Poincaré
inequality with explicit factor `U.m²`, and inverse-H additivity/parallelogram
and flux-gluing residual bounds. The grid version derives the difference
identity from `celj_peak_value`.

The cell quadratic evaluation is still a hypothesis, not the random `celiso`
asymptotic. No stationary tiled trial, offset average, higher cell moments,
stationary stream-tail estimate, or final `celres` theorem is supplied. These
are deterministic pieces, not an unconditional small-mass response proof.

## Actual two-fibre conditional mass

`TorusLimit/AbsoluteProfileActualConditionalMass.lean` proves the exact
original `actual_conditionalMass_cases` statement. The rejected rewrite was
repaired by normalizing both weighted indicators and using the environment/
profile ratio equation in the correct direction. Nonemptiness, all-neighbours-
one, insertion and positive-wiring hypotheses are unchanged. This is a finite
two-fibre law, not a general CBC or outer-law theorem.

## Adapted boundary intervals and local couplings

- `TorusLimit/AdaptedAbsoluteBoundary.lean` defines disjoint `Bpos`/`Bsym`,
  ordered extended-integer interval constraints, signed and nonnegative
  compatible profiles, and actual compatible zero-winding environments. It
  proves admissibility/nonemptiness equivalents, exact `2^k` fiber weights,
  normalized absolute-profile and point-profile laws, and an exact equivalence
  with the existing positive-wiring model. Source correspondence was checked
  against DCHLRR arXiv:1911.00092v2 §2.1. Intervals are the assigned ordered
  specialization of the paper's more general set-valued conditions. No CBC,
  interval FKG, arbitrary-wiring law, or DCHLRR variance theorem is proved.
- `TorusLimit/AbsoluteProfileLocalFibers.lean` classifies common-neighbour and
  unequal-neighbour fibers, including forbidden values. It proves the exact
  uniform-two-point and singleton heat-bath kernels and constructs local
  ordered couplings. Positive-support equality derives the equal weights in
  the `m ≥ 2` branch. It does not cover nested wiring/general `κ`, assemble a
  global ordered update or convergence, or prove CBC.

## Verification status

All six member submissions were independently rebuilt by the coordinator with
standard axioms only. Their six integrated audits passed in the global script:
`Built 182 SquareIce modules` and `Verified 87 audits and scanned 182 Lean
source files`. Subsequent recovered cell-flux, two-stream, adapted-FKG,
coefficient and stream-resolvent results are documented in `WAVE22.md`; the
main theorem remains unproved and follow-up work continues.
