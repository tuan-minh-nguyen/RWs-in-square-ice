# Finite-cell duality and `celj` — checked status

## Sources

- **`FiniteCellDuality.lean`** (`import Mathlib`): the full finite-dimensional
  minimizer/duality layer, including the explicit coarse `Fin 4` matrix.
- **`CellDualityGrid.lean`**: specialization to the actual rectangular grid and
  actual `streamOperator`.  It explicitly depends on this file and on direction
  (1)'s `../m1/CellGrid.lean`; neither shared source is modified here.
- **`WeightedRect.lean`** (`import Mathlib`): an independent normalized
  rectangular weighted-space companion.  It proves the exact endpoint weights,
  unit marginal weight sums, and constants/means identities.  It is not needed
  for the `CellDualityGrid` specialization, which uses the more complete
  direction-(1) geometry.

All Lean sources use Lean **4.33.1**.  There is no `sorry`, `admit`, custom
axiom, or circular assumption.

## What is proved

`FiniteCellDuality.lean` constructs minimizers by orthogonal projection in the
residual space.  In particular it proves:

* `transportedMinimizer_energy_le` and `transportedMinimizer_unique`: the
  projected affine minimizer and uniqueness, with a linear datum map.
* `norm_residualTransform_sq`: the norm of the residual transform is exactly
  `ν‖F‖² + ν⁻¹‖J-KF‖²`, with all square-root normalization factors proved.
* `inner_cellOperator`: the block operator represents the same energy pairing.
  `cellOperator_exchange_inverse` proves the exact block-inverse identity
  `A S A S = I`, assuming only `K.adjoint = -K`.
* `freeVariation_orthogonal`: the actual finite-dimensional subspace identity
  `Wᗮ = S(C+V)`.  Constants and weighted means are related by the explicit
  adjoint identity; this is not postulated.
* `primalMinimizer_energy_le` and the packaged **`celmin`** `IsLeast` theorem:
  the `celmin` minimum.  The coarse operator is `M* A M`, and
  `coarseOperator_energy` identifies its quadratic form exactly.
  `coarseEquiv` constructs its inverse from positivity and the prescribed mean.
* **`celfree`** and `celfree_on_range`: the full mean-constrained minimum and
  its exact value `P · S A(U)⁻¹ S P`, with an explicit minimizer.
  `dualCoarse_le_coarse` proves `A_*(U) ≤ A(U)` by including the primal
  competitor in the free class.
* **`celj_peak` / `celj_peak_value` / `celj`**: the maximum over the actual
  submodule of gradients `w` with `(νI+K*)w ∈ L²_sol`.  The maximizer is
  `R-F`; the runtime expression includes both `-p·(a^t w)_U` and `q·(w)_U`.
  Its value is exactly `½ P·A(U)P - p·q`.
* `coarseMatrix`, `coarseMatrix4`, `coarseMatrix_quadratic`, and
  `coarseMatrix4_quadratic`: the literal `4×4` Gram matrix in the canonical
  basis and its quadratic form, with no hidden area or factor-of-two factors.

## Actual rectangular-grid specialization

`CellDualityGrid.lean` wraps `CellGrid`'s `Fin 2 → ℝ` constants and means as
`EuclideanSpace ℝ (Fin 2)` maps.  It proves all compatibility obligations:

* `datum_constant_inner` and `datum_mean_constant` (normalized weighted
  constants/means adjointness and inverse identity);
* `datum_constant_pot`, `datum_constant_sol`;
* `datum_mean_potZero`, `datum_mean_solZero`;
* `stream_skewAdjoint`.

The resulting **`grid_celmin`**, **`grid_celfree`**,
**`grid_dualCoarse_le_coarse`**, and **`grid_celj`** are conclusions for the
actual `Rect.EdgeField`,
`Rect.potZero`, `Rect.pot`, and `Rect.streamOperator`, not merely an abstract
inner-product-space example.  `mem_adjointHarmonic_dirichlet_iff` also writes
the `celj` constraint literally as vanishing pairing against every Dirichlet
gradient.

`WeightedRect.lean` independently checks the same normalization at a lower
level: `trap_sum_range`, `horizontal_weight_total`, `vertical_weight_total`,
`mean_constant`, and `constant_inner`.

## Verification performed

From this directory:

```bash
lean FiniteCellDuality.lean
lean WeightedRect.lean
lean -o .scratch/FiniteCellDuality.olean FiniteCellDuality.lean
LEAN_PATH="$PWD/.scratch:$PWD/../m1:$LEAN_PATH" lean CellDualityGrid.lean
```

Fresh imports and `#print axioms` were run for the principal abstract and
concrete theorems.  Every audited declaration depends only on the standard
`propext`, `Classical.choice`, and `Quot.sound`.

## Scope

This closes direction (2)'s finite-dimensional `celmin`/`celfree`/`celj` layer
and its rectangular-grid instantiation.  It does **not** claim gluing,
`celpert`, probabilistic contraction, homogenization, or `thm:main`.  Those
remain separate dependency-wave work.
