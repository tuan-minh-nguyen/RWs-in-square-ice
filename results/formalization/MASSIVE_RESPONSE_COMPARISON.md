# Direction 4: `celall`, massive response, and rate reduction

Two compiled Lean 4.33.1 modules are in this directory:

- `MassiveResponseComparison.lean` (imports the reviewed
  `SquareIce.Analysis.DissipativeSkewOperator`)
- `AlternatingComparison.lean` (imports only Mathlib)

They contain no `sorry`, custom `axiom`, or model-specific unproved premise.

## Proved massive-response layer

`MassiveResponseComparison.lean` constructs the positive Schur operator
`K = H - A H⁻¹ A = H + A† H⁻¹ A` for a `DissipativeSkewPair`. It proves:

- coercivity, bounded invertibility, and nonnegativity;
- `resolventQuadratic_eq_schurResponse`;
- `schurResponse_isGreatest` and `resolventQuadratic_isGreatest`, the exact
  variational formula with optimizer `K⁻¹V`;
- `resolventQuadratic_mass_comparison[_factors]`: if `0 < rho ≤ 1` and
  `rho * lambda ≤ mu ≤ lambda`, then
  `rho R(lambda) ≤ R(mu) ≤ rho⁻¹ R(lambda)`;
- `scaleSymmetric_resolventQuadratic_comparison`: for `nu ≥ 1`,
  `nu⁻¹ R₁(lambda) ≤ R_nu(nu*lambda) ≤ nu R₁(lambda)`;
- `hEnergy_approximation_le_hMinusEnergy` and
  `abs_hEnergy_sub_response_le`, the residual and final cross-term controls
  for `celmass2`. With `V = -F_i`, the residual is `(m+L)u + F_i`.

The scaling module proves `H_nu(nu*lambda) = nu H₁(lambda)` and the dual
inverse scaling `nu⁻¹`; it does not simply scale the whole skew Schur term.

## Proved `celall` scalar layer

`AlternatingComparison.lean` proves:

- `squared_step_sandwich`, retaining the square of the coefficient increment;
- `cycle_increment_comparison` and `cycle_growth_comparison`, the telescoped
  `celgrow` argument with explicit ratio constants;
- `affine_contraction_iter`, the geometric-sum form of repeated short-step
  defect contractions;
- `exists_contraction_power_mul_lt_quarter`, the numerical choice used for a
  fixed number of short comparisons.

## Deliberately external inputs

No cell minimizer is constructed here and no `celshort`, `celwide`, `celall`,
`celmass2`, Mikhlin/transference, finite-torus, quenched-probability, or local
mixing estimate is asserted. The residual theorem starts from an arbitrary
approximate vector and its exact residual. The scalar theorems start from the
stated increment inequalities. Consequently these files do **not** prove
`thm:main`; they complete deterministic algebraic layers to which those
model-specific inputs can be attached.

## Verification

From this directory, with the project root at `../../..`:

```bash
LEAN_PATH=../../../.lake/build/lib/lean:$LEAN_PATH \
  lean MassiveResponseComparison.lean
lean AlternatingComparison.lean
```

`Verification.lean` imports both modules and prints the axiom dependencies of
the main assembly theorems. Expected dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`.
