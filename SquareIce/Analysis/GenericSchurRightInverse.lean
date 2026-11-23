import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# A hypothesis-explicit Schur right inverse

This is an independent implementation of the standard block-elimination
calculation. No inverse is fabricated: right inverses of the pivot and of the
Schur complement are explicit arguments.
-/

namespace SquareIce.SourceAssessment

open Matrix

variable {m n R : Type*}

/-- The Schur complement determined by a specified pivot candidate `Ai`. -/
def schurComplement [Ring R] [Fintype m] (Ai : Matrix m m R)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) : Matrix n n R :=
  D - C * Ai * B

/-- The standard elimination candidate, using only the supplied matrices. -/
def schurRightCandidate [Ring R] [Fintype m] [Fintype n]
    (Ai : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (Si : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks (Ai + Ai * B * Si * C * Ai) (-(Ai * B * Si)) (-(Si * C * Ai)) Si

/-- Block elimination over any ring and arbitrary finite index types. -/
theorem fromBlocks_mul_schurRightCandidate [Ring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A Ai : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Si : Matrix n n R)
    (hA : A * Ai = 1)
    (hS : schurComplement Ai B C D * Si = 1) :
    fromBlocks A B C D * schurRightCandidate Ai B C Si = 1 := by
  have hD : D * Si = 1 + C * Ai * B * Si := by
    unfold schurComplement at hS
    rw [Matrix.sub_mul] at hS
    exact sub_eq_iff_eq_add.mp hS
  have h11 : A * (Ai + Ai * B * Si * C * Ai) + B * (-(Si * C * Ai)) = 1 := by
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
    have hAleft (T : Matrix m m R) : A * (Ai * T) = T := by
      rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    rw [hAleft, hA]
    abel
  have h12 : A * (-(Ai * B * Si)) + B * Si = 0 := by
    have hAleft (T : Matrix m n R) : A * (Ai * T) = T := by
      rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    rw [Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
    rw [hAleft]
    exact neg_add_cancel _
  have h21 : C * (Ai + Ai * B * Si * C * Ai) + D * (-(Si * C * Ai)) = 0 := by
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
    have hDleft (T : Matrix n m R) : D * (Si * T) = T + C * (Ai * (B * (Si * T))) := by
      rw [← Matrix.mul_assoc, hD]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hDleft]
    abel
  have h22 : C * (-(Ai * B * Si)) + D * Si = 1 := by
    rw [Matrix.mul_neg, hD]
    simp only [Matrix.mul_assoc]
    abel
  unfold schurRightCandidate
  rw [Matrix.fromBlocks_multiply, h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Under a commutative entry ring, the right inverse is the nonsingular
matrix inverse. The assumptions remain explicit proof obligations. -/
theorem fromBlocks_inv_eq_schurRightCandidate [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A Ai : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Si : Matrix n n R)
    (hA : A * Ai = 1)
    (hS : schurComplement Ai B C D * Si = 1) :
    (fromBlocks A B C D)⁻¹ = schurRightCandidate Ai B C Si :=
  Matrix.inv_eq_right_inv
    (fromBlocks_mul_schurRightCandidate A Ai B C D Si hA hS)

/-- The same statement on an arbitrary sum-indexed matrix.  This is the
carrier-level bridge: no preliminary `Fin` reindexing is required. -/
theorem inv_eq_schurRightCandidate_toBlocks [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix (m ⊕ n) (m ⊕ n) R) (Ai : Matrix m m R) (Si : Matrix n n R)
    (hA : M.toBlocks₁₁ * Ai = 1)
    (hS : schurComplement Ai M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ * Si = 1) :
    M⁻¹ = schurRightCandidate Ai M.toBlocks₁₂ M.toBlocks₂₁ Si := by
  rw [← Matrix.fromBlocks_toBlocks M]
  exact fromBlocks_inv_eq_schurRightCandidate
    M.toBlocks₁₁ Ai M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ Si hA hS

/-- The constant nonzero rectangular block used in the example. -/
def boolUnitOnes : Matrix Bool Unit ℝ := fun _ _ => 1

/-- A concrete real example whose two block index types are not `Fin`. -/
theorem bool_unit_real_block_elimination :
    fromBlocks (1 : Matrix Bool Bool ℝ) boolUnitOnes 0 (1 : Matrix Unit Unit ℝ) *
      fromBlocks 1 (-boolUnitOnes) 0 1 = 1 := by
  have h := fromBlocks_mul_schurRightCandidate
    (1 : Matrix Bool Bool ℝ) 1 boolUnitOnes
    (0 : Matrix Unit Bool ℝ) 1 1 (by simp) (by simp [schurComplement])
  simpa [schurRightCandidate] using h

#check @SquareIce.SourceAssessment.schurComplement
#check @SquareIce.SourceAssessment.schurRightCandidate
#check @SquareIce.SourceAssessment.fromBlocks_mul_schurRightCandidate
#check @SquareIce.SourceAssessment.fromBlocks_inv_eq_schurRightCandidate
#check @SquareIce.SourceAssessment.inv_eq_schurRightCandidate_toBlocks
#check @SquareIce.SourceAssessment.bool_unit_real_block_elimination

#print axioms SquareIce.SourceAssessment.fromBlocks_mul_schurRightCandidate
#print axioms SquareIce.SourceAssessment.fromBlocks_inv_eq_schurRightCandidate
#print axioms SquareIce.SourceAssessment.inv_eq_schurRightCandidate_toBlocks
#print axioms SquareIce.SourceAssessment.bool_unit_real_block_elimination

end SquareIce.SourceAssessment
