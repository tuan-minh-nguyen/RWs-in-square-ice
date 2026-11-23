import SquareIce.Components.OriginalCellProjectedResponse

/-!
# Exact off-axis defect of the original finite-orbit cell response

This module compares the pp/qq contribution at the source datum `(x, s*x)`
with the scalar formula obtained after algebraic quarter-turn projection.
Both sides use the genuine integral response matrices of the original
sixteen-sample finite-orbit model.  Cross blocks are deliberately excluded:
no assertion is made that they vanish for this model.

The original contribution is not equal to its projected scalar formula
off-axis.  The defect is exactly a multiple of `x 0 * x 1`, with opposite
signs on the two diagonals.  Thus neither possible one-sided global transfer
between the original and projected pp/qq contributions is valid.  We also
prove sharp upper and lower quadratic bounds for the original contribution.
This is a constrained finite-model computation, not `celiso`, `celmass2`, a
physical massive-response estimate, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.FiniteOrbitExample.ProjectedCellResponse

open OriginalCell
open SquareIce FiniteCell CelisoCorner
open FiniteCell.CellIsotropy

noncomputable section

/-- The original pp/qq contribution at datum `(x, projectedS • x)`.
The two matrices are expectations under the actual original finite-orbit law.
No pq or qp term is included or asserted to be zero. -/
def originalPPQQDatumEnergy (x : Fin 2 → ℝ) : ℝ :=
  x ⬝ᵥ ppResponseMatrix *ᵥ x +
    (projectedS • x) ⬝ᵥ qqResponseMatrix *ᵥ (projectedS • x)

/-- The corresponding contribution after algebraic isotropic projection.
This is a matrix projection, not an environmental symmetrization. -/
def projectedPPQQDatumEnergy (x : Fin 2 → ℝ) : ℝ :=
  x ⬝ᵥ isotropicPart originalPP *ᵥ x +
    (projectedS • x) ⬝ᵥ isotropicPart originalQQ *ᵥ (projectedS • x)

/-- Exact diagonalization of the genuine original pp/qq contribution.
The two eigen-directions are `(1,1)` and `(1,-1)`. -/
theorem originalPPQQDatumEnergy_quadratic (x : Fin 2 → ℝ) :
    originalPPQQDatumEnergy x =
      (8554291 / 7083004 : ℝ) * (x 0 + x 1) ^ 2 +
        (4624209 / 3655744 : ℝ) * (x 0 - x 1) ^ 2 := by
  rw [originalPPQQDatumEnergy, ← originalPP_eq_ppResponseMatrix,
    ← originalQQ_eq_qqResponseMatrix, originalPP_quadratic, originalQQ_quadratic]
  simp only [Pi.smul_apply, smul_eq_mul, projectedS_eq]
  ring

/-- The projected formula is exactly the source-shaped scalar evaluation
`s * (1 + d/2) * |x|² + s * |x|²` with the projected finite-model constants. -/
theorem projectedPPQQDatumEnergy_quadratic (x : Fin 2 → ℝ) :
    projectedPPQQDatumEnergy x =
      (2 * projectedS + projectedS * projectedD / 2) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [projectedPPQQDatumEnergy, isotropicPart_quadratic, isotropicPart_quadratic]
  simp only [originalPP, originalQQ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.smul_apply, smul_eq_mul, projectedS_eq, projectedD_eq]
  ring

/-- Rational normalization of the projected scalar coefficient. -/
theorem projectedPPQQDatumEnergy_eq (x : Fin 2 → ℝ) :
    projectedPPQQDatumEnergy x =
      (1172465 / 474176 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [projectedPPQQDatumEnergy_quadratic]
  norm_num [projectedS_eq, projectedD_eq]

/-- **Exact transfer defect.**  The original pp/qq contribution equals the
projected scalar formula plus this signed off-axis term. -/
theorem originalPPQQDatumEnergy_sub_projected (x : Fin 2 → ℝ) :
    originalPPQQDatumEnergy x - projectedPPQQDatumEnergy x =
      -(6481823 / 56664032 : ℝ) * (x 0 * x 1) := by
  rw [originalPPQQDatumEnergy_quadratic, projectedPPQQDatumEnergy_eq]
  ring

/-- The scalar formula agrees with the original contribution on coordinate
axes, so an axis-only check cannot detect the off-axis obstruction. -/
theorem originalPPQQDatumEnergy_axis (x : Fin 2 → ℝ)
    (hx : x 0 = 0 ∨ x 1 = 0) :
    originalPPQQDatumEnergy x = projectedPPQQDatumEnergy x := by
  have h := originalPPQQDatumEnergy_sub_projected x
  rcases hx with hx | hx <;> rw [hx] at h <;> simp at h ⊢ <;> linarith

/-- Sharp lower quadratic bound for the actual original integral pp/qq
contribution. -/
theorem originalPPQQDatumEnergy_rayleigh_lower (x : Fin 2 → ℝ) :
    (8554291 / 3541502 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤
      originalPPQQDatumEnergy x := by
  rw [originalPPQQDatumEnergy_quadratic]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Sharp upper quadratic bound for the actual original integral pp/qq
contribution.  This is a finite cell-response contribution, not an upper
bound for the full-plane massive response. -/
theorem originalPPQQDatumEnergy_rayleigh_upper (x : Fin 2 → ℝ) :
    originalPPQQDatumEnergy x ≤
      (4624209 / 1827872 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [originalPPQQDatumEnergy_quadratic]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Both sharp constants are attained on the two diagonal directions. -/
theorem originalPPQQDatumEnergy_rayleigh_sharpness :
    originalPPQQDatumEnergy ![1, 1] =
        (8554291 / 3541502 : ℝ) * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
      originalPPQQDatumEnergy ![1, -1] =
        (4624209 / 1827872 : ℝ) * ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) := by
  constructor
  · rw [originalPPQQDatumEnergy_quadratic]
    norm_num
  · rw [originalPPQQDatumEnergy_quadratic]
    norm_num

/-- On `(1,1)` the original contribution is strictly below its scalar
projection, despite equality on the coordinate axes. -/
theorem originalPPQQDatumEnergy_lt_projected_diagonal :
    originalPPQQDatumEnergy ![1, 1] < projectedPPQQDatumEnergy ![1, 1] := by
  have h := originalPPQQDatumEnergy_sub_projected (![1, 1] : Fin 2 → ℝ)
  norm_num at h ⊢
  linarith

/-- On `(1,-1)` the inequality reverses.  Consequently the projected scalar
formula is not a global upper bound for the original pp/qq contribution. -/
theorem projectedPPQQDatumEnergy_lt_original_antidiagonal :
    projectedPPQQDatumEnergy ![1, -1] < originalPPQQDatumEnergy ![1, -1] := by
  have h := originalPPQQDatumEnergy_sub_projected (![1, -1] : Fin 2 → ℝ)
  norm_num at h ⊢
  linarith

/-- No global transfer of the original pp/qq contribution to the projected
scalar upper side is possible without retaining the defect. -/
theorem not_originalPPQQDatumEnergy_le_projected :
    ¬ (∀ x : Fin 2 → ℝ,
      originalPPQQDatumEnergy x ≤ projectedPPQQDatumEnergy x) := by
  intro h
  exact (not_lt_of_ge (h ![1, -1]))
    projectedPPQQDatumEnergy_lt_original_antidiagonal

/-- The reverse one-sided transfer fails as well. -/
theorem not_projectedPPQQDatumEnergy_le_original :
    ¬ (∀ x : Fin 2 → ℝ,
      projectedPPQQDatumEnergy x ≤ originalPPQQDatumEnergy x) := by
  intro h
  exact (not_lt_of_ge (h ![1, 1]))
    originalPPQQDatumEnergy_lt_projected_diagonal

end
end SquareIce.FiniteOrbitExample.ProjectedCellResponse
