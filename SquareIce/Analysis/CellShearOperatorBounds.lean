import SquareIce.Analysis.CellShortInterval

/-!
# Operator-norm bounds for the actual cell shear

This module supplies the deterministic matrix part of `celnewup`.  The shear
is the one implemented in `CellShortInterval`, not an arbitrary perturbation.
All constants are explicit.  Probabilistic oscillation estimates and the cell
assembly theorem are deliberately not asserted here.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation

namespace SquareIce.FiniteCell.ShortInterval

/-- The Euclidean space on which the genuine `l2` matrix norm acts. -/
abbrev Euc4 := EuclideanSpace ℝ (Fin 4)

/-- Cauchy--Schwarz and the definition of the `l2` operator norm give a
bilinear bound; symmetry or positivity of `A` is not needed. -/
lemma abs_dotProduct_mulVec_le_l2 (A : Mat) (x y : Euc4) :
    |star x ⬝ᵥ (A *ᵥ y)| ≤ ‖A‖ * ‖x‖ * ‖y‖ := by
  let Ay : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (A *ᵥ y)
  have hAy : ‖Ay‖ ≤ ‖A‖ * ‖y‖ := A.l2_opNorm_mulVec y
  have hC := abs_real_inner_le_norm Ay x
  have hid : |star x ⬝ᵥ (A *ᵥ y)| = |inner ℝ Ay x| := by
    simp [Ay, EuclideanSpace.inner_eq_star_dotProduct]
  rw [hid]
  calc
    |inner ℝ Ay x| ≤ ‖Ay‖ * ‖x‖ := hC
    _ ≤ (‖A‖ * ‖y‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hAy (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ * ‖y‖ := by ring

/-- The exact two-entry shear generator doubles at most the Euclidean norm.
The other two coordinates can only improve the constant. -/
lemma norm_shearGenerator_mulVec_le (x : Euc4) :
    ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (shearGenerator *ᵥ x)‖ ≤
      2 * ‖x‖ := by
  let y : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (shearGenerator *ᵥ x)
  have hsq : ‖y‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four]
    change (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 ≤
      2 ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)
    simp [y, shearGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val]
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hx : 0 ≤ 2 * ‖x‖ := by positivity
  nlinarith

/-- The complete linear term is the sum of the two off-diagonal bilinear
pairings. -/
lemma shearGenerator_firstOrder_dotProduct (A : Mat) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ ((shearGeneratorᴴ * A + A * shearGenerator) *ᵥ x) =
      star (shearGenerator *ᵥ x) ⬝ᵥ (A *ᵥ x) +
        star x ⬝ᵥ (A *ᵥ (shearGenerator *ᵥ x)) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

/-- One-cell form of the shear estimate in `celnewup`, with constant four.
The right side retains the unperturbed quadratic form, so weighted cell
sums can be compared with the average of the old matrices. -/
theorem gauged_dotProduct_le_add_operator_error (A : Mat) (c : ℝ) (x : Euc4) :
    star x ⬝ᵥ (((shearMatrix c)ᴴ * A * shearMatrix c) *ᵥ x) ≤
      star x ⬝ᵥ (A *ᵥ x) +
        (4 * |c| + 4 * c ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by
  let gx : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (shearGenerator *ᵥ x)
  have hg : ‖gx‖ ≤ 2 * ‖x‖ := norm_shearGenerator_mulVec_le x
  have hC1 : |star gx ⬝ᵥ (A *ᵥ x)| ≤ 2 * ‖A‖ * ‖x‖ ^ 2 := by
    calc
      |star gx ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * ‖gx‖ * ‖x‖ :=
        abs_dotProduct_mulVec_le_l2 A gx x
      _ ≤ ‖A‖ * (2 * ‖x‖) * ‖x‖ := by gcongr
      _ = 2 * ‖A‖ * ‖x‖ ^ 2 := by ring
  have hC2 : |star x ⬝ᵥ (A *ᵥ gx)| ≤ 2 * ‖A‖ * ‖x‖ ^ 2 := by
    calc
      |star x ⬝ᵥ (A *ᵥ gx)| ≤ ‖A‖ * ‖x‖ * ‖gx‖ :=
        abs_dotProduct_mulVec_le_l2 A x gx
      _ ≤ ‖A‖ * ‖x‖ * (2 * ‖x‖) := by gcongr
      _ = 2 * ‖A‖ * ‖x‖ ^ 2 := by ring
  have hQ : star gx ⬝ᵥ (A *ᵥ gx) ≤ 4 * ‖A‖ * ‖x‖ ^ 2 := by
    calc
      star gx ⬝ᵥ (A *ᵥ gx) ≤ |star gx ⬝ᵥ (A *ᵥ gx)| := le_abs_self _
      _ ≤ ‖A‖ * ‖gx‖ * ‖gx‖ := abs_dotProduct_mulVec_le_l2 A gx gx
      _ ≤ ‖A‖ * (2 * ‖x‖) * (2 * ‖x‖) := by gcongr
      _ = 4 * ‖A‖ * ‖x‖ ^ 2 := by ring
  have hLinearAbs :
      |star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)| ≤
        4 * ‖A‖ * ‖x‖ ^ 2 := by
    calc
      |star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)| ≤
          |star gx ⬝ᵥ (A *ᵥ x)| + |star x ⬝ᵥ (A *ᵥ gx)| := abs_add_le _ _
      _ ≤ 2 * ‖A‖ * ‖x‖ ^ 2 + 2 * ‖A‖ * ‖x‖ ^ 2 := add_le_add hC1 hC2
      _ = 4 * ‖A‖ * ‖x‖ ^ 2 := by ring
  have hmulC : c * (star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)) ≤
      |c| * (4 * ‖A‖ * ‖x‖ ^ 2) := by
    calc
      c * (star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)) ≤
          |c * (star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx))| := le_abs_self _
      _ = |c| * |star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)| := abs_mul _ _
      _ ≤ |c| * (4 * ‖A‖ * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hLinearAbs (abs_nonneg c)
  have hmulQ : c ^ 2 * (star gx ⬝ᵥ (A *ᵥ gx)) ≤
      c ^ 2 * (4 * ‖A‖ * ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hQ (sq_nonneg c)
  rw [gauged_dotProduct_expand, shearGenerator_firstOrder_dotProduct,
    dotProduct_conjTranspose_mul_mul]
  change star x ⬝ᵥ (A *ᵥ x) +
      c * (star gx ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (A *ᵥ gx)) +
      c ^ 2 * (star gx ⬝ᵥ (A *ᵥ gx)) ≤ _
  nlinarith

/-- The matrix appearing after the constant-height gauge of one old cell. -/
def shearedCellMatrix (A : Mat) (c : ℝ) : Mat :=
  (shearMatrix c)ᴴ * A * shearMatrix c

/-- Its explicit operator-norm error amplitude. -/
noncomputable def shearError (A : Mat) (c : ℝ) : ℝ :=
  (4 * |c| + 4 * c ^ 2) * ‖A‖

lemma shearError_eq (A : Mat) (c : ℝ) :
    shearError A c = (4 * |c| + 4 * c ^ 2) * ‖A‖ := rfl

lemma normalizedShearError {s : ℝ} (hs : 0 < s) (A : Mat) (c : ℝ) :
    shearError A (c / s) =
      (4 * |c| / s + 4 * c ^ 2 / s ^ 2) * ‖A‖ := by
  rw [shearError, abs_div, abs_of_pos hs, div_pow]
  ring

/-- The same one-cell bound after normalization by the positive effective
coefficient `s`. -/
theorem normalized_gauged_dotProduct_le_add_operator_error {s : ℝ}
    (hs : 0 < s) (A : Mat) (c : ℝ) (x : Euc4) :
    star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) ≤
      star x ⬝ᵥ (A *ᵥ x) +
        (4 * |c| / s + 4 * c ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by
  have h := gauged_dotProduct_le_add_operator_error A (c / s) x
  rw [abs_div, abs_of_pos hs, div_pow] at h
  change star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) ≤ _ at h
  convert h using 1
  ring

lemma dotProduct_one_eq_norm_sq (x : Euc4) :
    star x ⬝ᵥ ((1 : Mat) *ᵥ x) = ‖x‖ ^ 2 := by
  rw [Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact real_inner_self_eq_norm_sq x

/-- Loewner form of the one-cell shear estimate. -/
theorem shearedCellMatrix_le_majorant (A : Mat) (hA : A.IsSymm) (c : ℝ) :
    ((A + shearError A c • (1 : Mat)) - shearedCellMatrix A c).PosSemidef := by
  have hSherm : (shearedCellMatrix A c).IsHermitian := by
    exact Matrix.isHermitian_conjTranspose_mul_mul (shearMatrix c)
      (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hSsymm : (shearedCellMatrix A c).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hSherm
  apply posSemidef_sub_of_dotProduct_le hSsymm
    (hA.add ((by simp : (1 : Mat).IsSymm).smul _))
  intro y
  let x : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm y
  have h := gauged_dotProduct_le_add_operator_error A c x
  change star x ⬝ᵥ (shearedCellMatrix A c *ᵥ x) ≤ _ at h
  calc
    star y ⬝ᵥ (shearedCellMatrix A c *ᵥ y) ≤
        star y ⬝ᵥ (A *ᵥ y) + shearError A c * ‖x‖ ^ 2 := by
      simpa [shearError, x] using h
    _ = star y ⬝ᵥ ((A + shearError A c • (1 : Mat)) *ᵥ y) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      change star x ⬝ᵥ (A *ᵥ x) + shearError A c * ‖x‖ ^ 2 =
        star x ⬝ᵥ (A *ᵥ x) + shearError A c * (star x ⬝ᵥ ((1 : Mat) *ᵥ x))
      rw [dotProduct_one_eq_norm_sq]

/-- Nonnegative cell weights assemble the shear bounds into one comparison
with the weighted average of the old matrices. -/
theorem convexCombination_shearedCellMatrix_le
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (A : ι → Mat) (c : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hA : ∀ i ∈ t, (A i).IsSymm) :
    ((convexCombination t w A +
        (∑ i ∈ t, w i * shearError (A i) (c i)) • (1 : Mat)) -
      convexCombination t w (fun i => shearedCellMatrix (A i) (c i))).PosSemidef := by
  have h := convexCombination_posSemidef_sub t w
    (fun i => shearedCellMatrix (A i) (c i))
    (fun i => A i + shearError (A i) (c i) • (1 : Mat)) hw
    (fun i hi => shearedCellMatrix_le_majorant (A i) (hA i hi) (c i))
  convert h using 1
  congr 2
  simp only [convexCombination, smul_add, smul_smul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_smul]

/-- Normalized form actually used in `celnewup`: each old cell has its own
constant `c i`, a common positive divisor `s`, and its genuine `l2` norm.
No smallness, sign-centering, or probabilistic hypothesis is required. -/
theorem convexCombination_normalizedShearedCellMatrix_le
    {ι : Type*} (t : Finset ι) (w : ι → ℝ) (A : ι → Mat) (c : ι → ℝ)
    {s : ℝ} (hs : 0 < s)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hA : ∀ i ∈ t, (A i).IsSymm) :
    ((convexCombination t w A +
        (∑ i ∈ t, w i *
          ((4 * |c i| / s + 4 * c i ^ 2 / s ^ 2) * ‖A i‖)) • (1 : Mat)) -
      convexCombination t w
        (fun i => shearedCellMatrix (A i) (c i / s))).PosSemidef := by
  have h := convexCombination_shearedCellMatrix_le t w A (fun i => c i / s)
    hw hA
  simp_rw [normalizedShearError hs] at h
  exact h

#print axioms gauged_dotProduct_le_add_operator_error
#print axioms shearedCellMatrix_le_majorant
#print axioms convexCombination_normalizedShearedCellMatrix_le

end SquareIce.FiniteCell.ShortInterval
