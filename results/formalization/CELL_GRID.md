# Finite rectangular cell grid — proof status

## Deliverable and check

`CellGrid.lean` is a standalone, Mathlib-only Lean 4.33.1 module in
`SquareIce.CellGrid`. It was checked with:

```bash
lean CellGrid.lean
```

There are no `sorry`, `admit`, custom `axiom`, or unsafe declarations. The file
uses classical finite-dimensional Riesz representation and the corresponding
inner-product norm. `Axioms.lean` audits the main declarations.

## Mathematical conventions

`Rect` consists of positive side lengths `m,n`; its vertices are
`Fin (m+1) × Fin (n+1)`. Horizontal and vertical positive bonds are distinct
finite types. The grid is anchored at zero; translating it is reindexing, not a
new analytic result. Degenerate cells are deliberately excluded.

`coordWeight` is exactly `1/2` at the two interval endpoints and `1` inside.
`vertexWeight`, `edgeWeight`, `vertexInner`, and `edgeInner` implement (celk)
with division by `m*n`. `edgeCore` proves positive definiteness, so `EdgeField`
has the actual weighted real inner-product norm, not an abstract substitute.
`norm_sq_eq_sum` gives the normalized weighted sum directly.

`pot = LinearMap.range gradient`, `potZero` is the range of the gradient on the
Dirichlet vertex submodule, `solZero = potᗮ`, and `sol = potZeroᗮ`.

## Proved discrete results

### Normalization and means

* `coordWeight_sum`, `hWeight_sum`, `vWeight_sum`, `total_vertexWeight` prove the
  exact mass identities, including both endpoint half-weights.
* `constantField_norm_sq` proves `‖p‖_U² = p₀²+p₁²`.
* `edgeMean_dirichletGradient` proves both mean zeroes for a zero-boundary
  gradient by coordinate-line telescoping.
* `edgeMean_solZero` proves both mean zeroes for a member of `solZero`, by
  testing against the actual affine coordinate gradients.
* `vertexMean_const` gives the exact normalized constant mean.

### Actual stream operator (celk)

`faceA`, `faceB`, and `streamForm` are literal finite face averages and the form
`-(2/area) * ∑ h*(aF*bH-bF*aH)`. `streamOperator` is obtained by Riesz
representation in this weighted inner product.

* `streamOperator_inner` is precisely the defining (celk) pairing.
* `streamOperator_skew`, `streamOperator_inner_self`, and
  `streamOperator_adjoint` prove the adjoint signs and `K.adjoint = -K`.
* `sum_adjacent_average_fin`, `sum_faceA`, and `sum_faceB` account for the exact
  boundary multiplicities.
* `streamOperator_const_constant` proves
  `K_{c,U}p = C_c p`, where `gaugeMap c p = (-2*c*p₁, 2*c*p₀)` on components.

### Constant-stream boundary solenoidality

`Natural.rectSum_jac_zero` proves the finite 2D Jacobian cancellation by
expanding into four explicitly telescoping pairs. No torus or periodic extension
is hidden in the proof. `face_gradient_jac` transports it to the finite face
model. Consequently:

* `streamOperator_const_dirichletGradient_solZero` proves
  `K_{c,U}∇u ∈ L²_sol,0(U)` for every Dirichlet potential `u`;
* `streamOperator_const_map_potZero` packages this as
  `(potZero).map K_c ≤ solZero`, the geometric input used by abstract gauge
  covariance.

### Exact operator-norm bound

If `|h x| ≤ δ` on every face, scaled Young's inequality and the exact edge/face
weight identities prove:

* `abs_streamForm_le_two`:
  `|streamForm h F H| ≤ 2*δ*‖F‖*‖H‖`;
* `streamOperator_norm_apply_le`:
  `‖K_h H‖ ≤ 2*δ*‖H‖`;
* `streamOperator_opNorm_le`:
  `‖K_h.toContinuousLinearMap‖ ≤ 2*δ`.

The constant is exactly `2`, independent of `m,n`; no cell-size-dependent matrix
bound is used. The scaled estimate `abs_streamForm_le_scaled` is retained too.
The pointwise bound on `h` implies `δ ≥ 0` via `delta_nonneg_of_bound`.

## Interfaces and scope

The three grid facts needed by the separately reviewed `celpert` layer are
available under `streamOperator_const_map_potZero`,
`streamOperator_const_constant`, and `streamOperator_opNorm_le`. This file does
not import or edit that layer or the coordinator's root modules.

This is actual finite-rectangle code. It does not purport to prove partition
gluing, `celfree`, `celj`, `celosc2`, a probabilistic contraction,
homogenization, or `thm:main`. Those remain separate integrations or later
results.
