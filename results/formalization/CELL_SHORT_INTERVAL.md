# Short logarithmic cutoff interval (`celshort`)

`CellShortInterval.lean` is a sorry-free Lean 4.33.1 module for deterministic
steps in the proof of `main.tex:proposition celshort`. It intentionally does
**not** state that it proves `celshort`, `thm:main`, or any probabilistic input.

## Proved contents

* Exact shear-generator algebra `T_c = 1 + cZ`, `Z^2 = 0`, and
  `T_cᵀ A T_c = A + cL(A) + c²Q(A)`.
* Centered finite-sign averaging, including an arbitrary old configuration
  averaged against an independent Boolean product of new signs. Coefficients
  may be old-dependent (zero coefficients can represent restriction to the
  protective-circuit event).
* The normalized second-order estimate with the paper's coefficient `4`:
  from the flux-form bound `A_qq ≤ ν⁻¹I`, the centered response is at most
  `4ν⁻¹ E₂/s |p|²`. An old/new product-space version is included.
* The exact identity
  `2(ab-1) = 2b(a+b-2) - 2(b-1)^2`, a refined mixed-error inequality, and
  `|s/b-s| ≤ 2C(sd+(log s)^2)` under `b≥1/2` and the source normalization error.
* Symmetric-operator Rayleigh-norm estimates and the matrix/CLM consequence
  `(1+u)⁻¹I ≤ A ≤ (1+u)I ⇒ ‖A-I‖ ≤ u`, using the actual Euclidean operator
  norm. The proof uses the valid lower coefficient `1-u/(1+u)`.
* Positive-semidefinite preservation under nonnegative weighted cell sums and
  the corresponding exact trace identity/order.

## Inputs still external to this module

1. Regularization and band oscillation `celreg`, `celregmx`, `celsmall`,
   including the exponent/threshold choices preceding the proof of `celshort`.
2. Local mixing/checkerboard averaging `celav`, `celavp`; no square-ice
   independence is asserted here. The finite Boolean product models **only**
   the conditional independent component signs supplied by the model.
3. Two-opposite-circuit construction on old cells, its failure probability,
   centered new-sign conditional law, and the second moment coming from
   `celmom` and `celwidth`.
4. Gluing and comparison `celnewup`, duality for the lower matrix bound,
   exceptional-event estimates `celnewgd`, and rough/Hölder bounds `celrough`.
5. Coarse-cell decay `celdec`, starting/final energy inputs `celstart` and
   `celbal`, and the final selection of `d₀`, `θ₁`, `s`, `M`, and thresholds.

The mixed normalization/energy error is kept explicit rather than replaced by
an assumed target contraction estimate.

## Verification

From this directory, with the project root three levels above:

```sh
LEAN_PATH=../../../.lake/build/lib/lean:$LEAN_PATH \
  lean -o CellShortInterval.olean CellShortInterval.lean
LEAN_PATH=.:../../../.lake/build/lib/lean:$LEAN_PATH \
  lean CellShortIntervalAudit.lean
```

The audit reports only the standard `propext`, `Classical.choice`, and
`Quot.sound` axioms for the checked declarations: no `sorryAx` or custom
axioms. The imported root API currently places the cell perturbation
operations in `SquareIce.FiniteCell.Perturbation`.
