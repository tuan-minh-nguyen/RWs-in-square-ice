# Full-plane tilt derivatives and raw moments

## Proved declarations

`FullPlaneTiltMoments.lean` works with the actual `jointClockSkeletonLaw`,
`skeletonLaw`, and `timeDisplacementLaw` from
`SquareIce.Probability.FullPlaneWalk`; every environment and starting point is
allowed.

- `timeCharacteristic_eq_integral_timeDisplacementLaw` identifies the
  phase-charged clock/skeleton integral with the characteristic function of
  the constructed continuous-time displacement law.
- `timeCharacteristic_eq_poisson_mixture` identifies it with the exact rate-two
  Poisson mixture of phase-charged skeleton expectations.
- `hasDerivAt_timeCharacteristic_update`,
  `hasDerivAt_timePhaseFirst_update`, and
  `hasDerivAt_deriv_timeCharacteristic` justify both differentiations under
  the integral, using respectively the integrable clock bounds `N` and `N²`.
- `deriv_timeCharacteristic_zero` gives the signed raw first coordinate
  moment:

  ```text
  D_u χ_i(u)|₀ = I * ∫ z, (coordinate_i z : ℂ) ∂timeDisplacementLaw ...
  ```

- `neg_deriv_deriv_timeCharacteristic_zero` gives the genuine raw second
  coordinate moment:

  ```text
  -D_u² χ_i(u)|₀ = ∫ z, (((coordinate_i z : ℝ)² : ℝ) : ℂ)
    ∂timeDisplacementLaw ...
  ```

- `sum_neg_deriv_deriv_timeCharacteristic_zero` sums the two coordinates and
  obtains the complex image of the real integral of `sqNorm`. Combining this
  with the pre-existing `quenched_sqNorm_le` therefore bounds the summed
  Hessian by `(2*t)^2 + 2*t`.

No finite-torus limit, stationary/Gibbs environment law, contraction
semigroup, quenched stationarity, or moment hypothesis is used. The proof uses
only `|X_i| ≤ N`, Poisson first/second moment integrability, the exact Fourier
phase derivative, and dominated differentiation on the constructed product
measure.

## Exact hypotheses and omissions

The main moment theorem takes exactly a fixed full-plane `Environment`,
`start : Lattice`, `t : ℝ`, `ht : 0 ≤ t`, and `i : Fin 2`. It is quenched (one
fixed environment at a time). It does **not** construct annealed environment
integration, prove full-plane increment stationarity, identify a tilted
contraction semigroup or resolvent, derive uniqueness of an infinite-volume
Green--Kubo limit, or prove the main asymptotic moment bounds. No placeholder
or conclusion-as-hypothesis bridge is supplied for those omissions.

## Rebuild and audit

Run from `.ultramath/smwq5xng9/m4`:

```bash
export LEAN_PATH="$PWD:$(cd ../../.. && pwd)/.lake/build/lib/lean:$LEAN_PATH"
lean -o FullPlaneTiltMoments.olean FullPlaneTiltMoments.lean \
  2>&1 | tee FullPlaneTiltMoments.build.log
lean FullPlaneTiltMomentsAudit.lean 2>&1 | tee FullPlaneTiltMomentsAudit.log
rg -n '\b(sorry|admit|axiom)\b' \
  FullPlaneTiltMoments.lean FullPlaneTiltMomentsAudit.lean
```

Both Lean commands pass with Lean 4.33.1. The placeholder/custom-axiom scan
returns no matches. The `#print axioms` output in the audit log lists only
`propext`, `Classical.choice`, and `Quot.sound` for every key declaration,
including both raw-moment theorems.
