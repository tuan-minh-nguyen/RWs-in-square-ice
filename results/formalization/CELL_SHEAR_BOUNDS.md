# Cell shear operator bounds (track 8)

## Result

`CellShearOperatorBounds.lean` proves a new deterministic finite input to the
`celnewup` step of `celshort`, using the actual `shearMatrix` and
`shearGenerator` from `SquareIce.Analysis.CellShortInterval` and the genuine
Euclidean (`l2`) matrix operator norm.

For every real `4 × 4` matrix `A`, every `c`, and every Euclidean vector `x`,
```
xᵀ T_cᵀ A T_c x ≤ xᵀ A x + (4 |c| + 4 c²) ‖A‖₂ ‖x‖².
```
Neither symmetry nor positivity of `A` is needed for this quadratic-form
estimate. The proof uses the exact nilpotent shear expansion, the explicit
bound `‖Gx‖ ≤ 2 ‖x‖`, and Cauchy--Schwarz against the `l2` operator norm.

For `s > 0`, symmetric old-cell matrices `A i`, and nonnegative weights `w i`,
the final theorem proves the Loewner comparison
```
∑ i, w i • T(c i / s)ᵀ A i T(c i / s)
  ≤ ∑ i, w i • A i
    + (∑ i, w i * (4 |c i| / s + 4 c i² / s²) * ‖A i‖₂) • I.
```
The Lean statement expresses this as positive semidefiniteness of the
corresponding difference. This is aggregation of matrix quadratic forms, not
a scalar test or a replacement cell model.

Main declarations:

- `gauged_dotProduct_le_add_operator_error`
- `normalized_gauged_dotProduct_le_add_operator_error`
- `shearedCellMatrix_le_majorant`
- `convexCombination_shearedCellMatrix_le`
- `convexCombination_normalizedShearedCellMatrix_le`

## Verification

Run from `.ultramath/smwq7ag31/m5/`:

```bash
export LEAN_PATH="$(cd ../../../.lake/build/lib/lean && pwd):$LEAN_PATH"
lean CellShearOperatorBounds.lean 2>&1 | tee build.log
```

The successful run has exit status zero and no diagnostics. A source scan also
finds no `sorry`, `admit`, or `axiom`. The `#print axioms` commands in the
module report exactly `[propext, Classical.choice, Quot.sound]` for the
per-cell estimate, its Loewner form, and the normalized weighted theorem.
The output is in `build.log`.

## Precisely what remains outside this module

This is not a proof of `celnewup`, `celshort`, `celwide`, or `thm:main`.
To use it in the square-ice proof one must still:

1. identify the actual normalized new finite-cell matrix with the displayed
   weighted sum of sheared old-cell matrices, including the separate
   nonconstant-stream perturbation from `celosc2`;
2. supply symmetry of the old-cell matrices and nonnegative cell-volume
   weights, and bound their genuine `l2` norms (for positive semidefinite cell
   matrices, the further replacement of the weighted norm sum by `tr S_V` is
   not proved here);
3. supply the true square-ice estimates for the constants `c_Q`, oscillations
   `δ_Q`, global height `H`, and the remaining perturbation `e_V`, including
   their required moments and protective-circuit events;
4. assemble those inputs with gluing and duality.

No external code or third-party source was added.
