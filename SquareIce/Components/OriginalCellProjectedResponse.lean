import SquareIce.Components.OriginalCellAnisotropy

/-!
# Quarter-turn projected response of the original finite-orbit cell

The root computes the original pp and qq entries on the genuine sixteen-sample
translation orbit.  This file packages them as matrices and proves sharp
Rayleigh bounds.  It then applies an algebraic quarter-turn isotropic
projection to those original matrices.  This projection does not replace or
symmetrize the environment law, and it does not assert that the original cell
is isotropic.  The projected scalar coefficients are recorded explicitly and
are not identified with the paper's global `bar s` and `d`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.FiniteOrbitExample.ProjectedCellResponse

open OriginalCell
open SquareIce FiniteCell CelisoCorner
open FiniteCell.CellIsotropy

noncomputable section

/-- The canonical coordinate test vector. -/
def axisVector (i : Fin 2) : Fin 2 → ℝ := ![![1, 0], ![0, 1]] i

/-- The exact original potential/potential matrix on the finite-orbit law. -/
def originalPP : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2847 / 1984, -191 / 1984], ![-191 / 1984, 2847 / 1984]]

/-- The exact original flux/flux matrix on the finite-orbit law. -/
def originalQQ : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![239 / 248, 9 / 248], ![9 / 248, 239 / 248]]

/-- The pp bilinear form obtained directly from the original cell response. -/
noncomputable def ppResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ∫ ω, originalEnvironmentEntry (potentialDatum (axisVector i))
    (potentialDatum (axisVector j)) ω ∂model.π

/-- The qq bilinear form obtained directly from the original cell response. -/
noncomputable def qqResponseMatrix : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  ∫ ω, originalEnvironmentEntry (fluxDatum (axisVector i))
    (fluxDatum (axisVector j)) ω ∂model.π

/-- All four pp entries agree with the original, non-symmetrized response. -/
theorem originalPP_eq_ppResponseMatrix : originalPP = ppResponseMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalPP, ppResponseMatrix, axisVector, original_pp00,
      original_pp01, original_pp10, original_pp11]

/-- All four qq entries agree with the original, non-symmetrized response. -/
theorem originalQQ_eq_qqResponseMatrix : originalQQ = qqResponseMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originalQQ, qqResponseMatrix, axisVector, original_qq00,
      original_qq01, original_qq10, original_qq11]

/-- Diagonalization by the two directions `(1,1)` and `(1,-1)` for pp. -/
theorem originalPP_quadratic (x : Fin 2 → ℝ) :
    x ⬝ᵥ originalPP *ᵥ x =
      (83 / 124 : ℝ) * (x 0 + x 1) ^ 2 +
        (1519 / 1984 : ℝ) * (x 0 - x 1) ^ 2 := by
  simp [originalPP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Diagonalization by the two directions `(1,1)` and `(1,-1)` for qq. -/
theorem originalQQ_quadratic (x : Fin 2 → ℝ) :
    x ⬝ᵥ originalQQ *ᵥ x =
      (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 +
        (115 / 248 : ℝ) * (x 0 - x 1) ^ 2 := by
  simp [originalQQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Sharp lower Rayleigh bound for the original pp block. -/
theorem originalPP_rayleigh_lower (x : Fin 2 → ℝ) :
    (83 / 62 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ originalPP *ᵥ x := by
  rw [originalPP_quadratic]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Sharp upper Rayleigh bound for the original pp block. -/
theorem originalPP_rayleigh_upper (x : Fin 2 → ℝ) :
    x ⬝ᵥ originalPP *ᵥ x ≤ (1519 / 992 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [originalPP_quadratic]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Sharp lower Rayleigh bound for the original qq block. -/
theorem originalQQ_rayleigh_lower (x : Fin 2 → ℝ) :
    (115 / 124 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ originalQQ *ᵥ x := by
  rw [originalQQ_quadratic]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Sharp upper Rayleigh bound for the original qq block. -/
theorem originalQQ_rayleigh_upper (x : Fin 2 → ℝ) :
    x ⬝ᵥ originalQQ *ᵥ x ≤ x 0 ^ 2 + x 1 ^ 2 := by
  rw [originalQQ_quadratic]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Both sharp pp constants are attained on the two diagonal directions. -/
theorem originalPP_rayleigh_sharpness :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ originalPP *ᵥ ![1, 1] =
        (83 / 62 : ℝ) * ((1 : ℝ) + 1) ∧
      (![1, -1] : Fin 2 → ℝ) ⬝ᵥ originalPP *ᵥ ![1, -1] =
        (1519 / 992 : ℝ) * ((1 : ℝ) + 1) := by
  constructor
  · rw [originalPP_quadratic]
    norm_num
  · rw [originalPP_quadratic]
    norm_num

/-- Both sharp qq constants are attained on the two diagonal directions. -/
theorem originalQQ_rayleigh_sharpness :
    (![1, -1] : Fin 2 → ℝ) ⬝ᵥ originalQQ *ᵥ ![1, -1] =
        (115 / 124 : ℝ) * ((1 : ℝ) + 1) ∧
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ originalQQ *ᵥ ![1, 1] =
        (1 : ℝ) + 1 := by
  constructor
  · rw [originalQQ_quadratic]
    norm_num
  · rw [originalQQ_quadratic]
    norm_num

/-- A nonzero real two-vector has strictly positive squared Euclidean norm. -/
lemma sum_sq_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 := by
  have hi : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hi
  fin_cases i
  · have hs := sq_pos_of_ne_zero hi
    positivity
  · have hs := sq_pos_of_ne_zero hi
    positivity

/-- The original pp block is positive definite, despite its nonzero
off-diagonal entries. -/
theorem originalPP_posDef : originalPP.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hpos : 0 < (83 / 62 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hs := sum_sq_pos_of_ne_zero hx
      positivity
    have hlt := hpos.trans_le (originalPP_rayleigh_lower x)
    simpa only [Pi.star_apply, star_trivial] using hlt

/-- The original qq block is positive definite, despite its nonzero
off-diagonal entries. -/
theorem originalQQ_posDef : originalQQ.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hpos : 0 < (115 / 124 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hs := sum_sq_pos_of_ne_zero hx
      positivity
    have hlt := hpos.trans_le (originalQQ_rayleigh_lower x)
    simpa only [Pi.star_apply, star_trivial] using hlt

/-- A real orthogonal quarter turn in datum coordinates. -/
def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]

/-- Algebraic projection of a two-by-two matrix onto its scalar symmetric
part.  For a symmetric matrix this is exactly the average of its two scalar
diagonal entries, with both off-diagonal entries killed. -/
def isotropicPart (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := (A 0 0 + A 1 1) / 2
  ![![a, 0], ![0, a]]

/-- For a symmetric matrix, the projection is the two-term conjugation
average by a quarter turn.  This is an identity on matrices, not an average
over environments. -/
theorem isotropicPart_eq_quarterTurn_average (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.IsSymm) : isotropicPart A = (1 / 2 : ℝ) •
      (A + quarterTurn.transpose * A * quarterTurn) := by
  have h01 : A 0 1 = A 1 0 := congrFun (congrFun hA 1) 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [isotropicPart, Matrix.smul_apply, Matrix.add_apply] <;>
    rw [Matrix.mul_apply] <;>
    simp [quarterTurn, Matrix.transpose, Matrix.mul_apply,
      Fin.sum_univ_two, h01] <;> ring

/-- The projected quadratic is the mean diagonal times the Euclidean norm. -/
theorem isotropicPart_quadratic (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ isotropicPart A *ᵥ x =
      ((A 0 0 + A 1 1) / 2) * (x 0 ^ 2 + x 1 ^ 2) := by
  simp [isotropicPart, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Positive mean diagonal gives a positive-definite isotropic projection. -/
theorem isotropicPart_posDef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : 0 < A 0 0 + A 1 1) : (isotropicPart A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hpos : 0 < ((A 0 0 + A 1 1) / 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      have hs := sum_sq_pos_of_ne_zero hx
      positivity
    rw [star_trivial] at *
    simpa only [Pi.star_apply, star_trivial, isotropicPart_quadratic] using hpos

/-- Mean original pp diagonal. -/
def projectedA : ℝ := 2847 / 1984

/-- Mean original qq diagonal. -/
def projectedB : ℝ := 239 / 248

/-- Scalar scale of the *projected original* finite-orbit response. -/
def projectedS : ℝ := projectedB⁻¹

/-- Nonnegative determinant defect of the projected original response.
This is deliberately named differently from the paper's global `d`. -/
def projectedD : ℝ := 2 * (projectedA * projectedB - 1)

@[simp] theorem projectedS_eq : projectedS = 248 / 239 := by
  norm_num [projectedS, projectedB]

@[simp] theorem projectedD_eq : projectedD = 188401 / 246016 := by
  norm_num [projectedD, projectedA, projectedB]

/-- Exact scalar pp part after projection. -/
theorem isotropicPart_originalPP :
    isotropicPart originalPP =
      (projectedS * (1 + projectedD / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [isotropicPart, originalPP, projectedS_eq, projectedD_eq] <;>
    norm_num

/-- Exact scalar qq part after projection. -/
theorem isotropicPart_originalQQ :
    isotropicPart originalQQ =
      projectedS⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [isotropicPart, originalQQ, projectedS_eq]

/-- The projected scale is at least the original unit symmetric coefficient. -/
theorem one_le_projectedS : 1 ≤ projectedS := by
  rw [projectedS_eq]
  norm_num

/-- The projected determinant defect is strictly positive here; nonnegativity
is all that is needed for the normalization `ab >= 1`. -/
theorem projectedD_pos : 0 < projectedD := by
  rw [projectedD_eq]
  norm_num

/-- The original pp matrix is genuinely anisotropic and is not made equal to
its projection by notation. -/
theorem originalPP_ne_isotropicPart : originalPP ≠ isotropicPart originalPP := by
  intro h
  have he := congrFun (congrFun h 0) 1
  norm_num [originalPP, isotropicPart] at he

/-- The original qq matrix is genuinely anisotropic and is not made equal to
its projection by notation. -/
theorem originalQQ_ne_isotropicPart : originalQQ ≠ isotropicPart originalQQ := by
  intro h
  have he := congrFun (congrFun h 0) 1
  norm_num [originalQQ, isotropicPart] at he

/-- Positive-definiteness of the projected original pp block. -/
theorem isotropicPart_originalPP_posDef : (isotropicPart originalPP).PosDef := by
  apply isotropicPart_posDef
  norm_num [originalPP]

/-- Positive-definiteness of the projected original qq block. -/
theorem isotropicPart_originalQQ_posDef : (isotropicPart originalQQ).PosDef := by
  apply isotropicPart_posDef
  norm_num [originalQQ]

/-- Strict positivity of the projected scalar response scale. -/
theorem projectedS_pos : 0 < projectedS := by
  exact lt_of_lt_of_le zero_lt_one one_le_projectedS

/-- The positivity statement transported back to the actual integral pp
response matrix, not merely to its explicit rational presentation. -/
theorem ppResponseMatrix_posDef : ppResponseMatrix.PosDef := by
  rw [← originalPP_eq_ppResponseMatrix]
  exact originalPP_posDef

/-- The lower Rayleigh estimate transported back to the actual integral pp
response matrix. -/
theorem ppResponseMatrix_rayleigh_lower (x : Fin 2 → ℝ) :
    (83 / 62 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ ppResponseMatrix *ᵥ x := by
  rw [← originalPP_eq_ppResponseMatrix]
  exact originalPP_rayleigh_lower x

/-- The positivity statement transported back to the actual integral qq
response matrix, not merely to its explicit rational presentation. -/
theorem qqResponseMatrix_posDef : qqResponseMatrix.PosDef := by
  rw [← originalQQ_eq_qqResponseMatrix]
  exact originalQQ_posDef

/-- The lower Rayleigh estimate transported back to the actual integral qq
response matrix. -/
theorem qqResponseMatrix_rayleigh_lower (x : Fin 2 → ℝ) :
    (115 / 124 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ qqResponseMatrix *ᵥ x := by
  rw [← originalQQ_eq_qqResponseMatrix]
  exact originalQQ_rayleigh_lower x

end
end SquareIce.FiniteOrbitExample.ProjectedCellResponse
