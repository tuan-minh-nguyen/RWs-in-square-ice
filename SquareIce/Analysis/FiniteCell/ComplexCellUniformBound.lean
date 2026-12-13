/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.ComplexCellContinuation

/-!
# The uniform bound in Lemma 6.10

For the two residual matrices of the cell, we test the normal equation at
a complex coefficient against the difference of the two responses. We then
apply the Cauchy–Schwarz inequality separately to the two residuals.
-/

open Set Matrix Complex
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace SquareIce.Analysis.ComplexCellContinuation

noncomputable section

variable {r₁ r₂ n k d : Type*} [Fintype r₁] [Fintype r₂] [Fintype n]
  [Fintype k] [Fintype d] [DecidableEq k]

/-- The bilinear quadratic form evaluated at a real vector. -/
def realDatumForm (A : Matrix d d ℂ) (P : d → ℝ) : ℂ :=
  (fun i => (P i : ℂ)) ⬝ᵥ (A *ᵥ fun i => (P i : ℂ))

lemma realDatumForm_differentiableOn {A : ℂ → Matrix d d ℂ}
    (h : DifferentiableOn ℂ A rightHalfPlane) (P : d → ℝ) :
    DifferentiableOn ℂ (fun z => realDatumForm (A z) P) rightHalfPlane := by
  simp only [realDatumForm, dotProduct, Matrix.mulVec]
  apply DifferentiableOn.fun_sum
  intro i _
  apply DifferentiableOn.mul (differentiableOn_const _)
  apply DifferentiableOn.fun_sum
  intro j _
  have hr := (differentiableOn_pi (𝕜 := ℂ) (Φ := A)).mp h i
  have he := (differentiableOn_pi (𝕜 := ℂ) (Φ := fun z => A z i)).mp hr j
  exact he.mul (differentiableOn_const _)

omit [Fintype n] in
private lemma real_conjTranspose {m : Type*} (A : Matrix n m ℝ) :
    (ofRealMatrix A)ᴴ = (ofRealMatrix A)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, ofRealMatrix]

private lemma test_response (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) (w : ℂ) (P : d → ℝ) :
    let x := fun i => (P i : ℂ)
    let Y (u : ℂ) := responseMatrix B D C₁ C₂ u *ᵥ x
    realDatumForm (coarseMatrix B D C₁ C₂ z) P =
      star (Y w) ⬝ᵥ (energyMatrix C₁ C₂ z *ᵥ Y z) := by
  classical
  intro x Y
  let ξ (u : ℂ) := (variationMatrix B C₁ C₂ u)⁻¹ *ᵥ
    (((ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ u * ofRealMatrix D) *ᵥ x)
  have hY (u : ℂ) : Y u = ofRealMatrix D *ᵥ x - ofRealMatrix B *ᵥ ξ u := by
    simp only [Y, responseMatrix, ξ, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  let V := energyMatrix C₁ C₂ z *ᵥ Y z
  have hV : (ofRealMatrix B)ᵀ *ᵥ V = 0 := by
    dsimp only [V, Y]
    rw [← real_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      normal_equation B D C₁ C₂ hB hKill hz, Matrix.zero_mulVec]
  have hperp (u : k → ℂ) : (ofRealMatrix B *ᵥ u) ⬝ᵥ V = 0 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hV, dotProduct_zero]
  have hx : star x = x := by ext i; simp [x]
  calc
    _ = Y z ⬝ᵥ V := by
      dsimp only [V, Y, x, realDatumForm, coarseMatrix]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    _ = star (Y w) ⬝ᵥ V := by
      rw [hY z, hY w, star_sub, star_mulVec, star_mulVec, hx,
        real_conjTranspose, real_conjTranspose, vecMul_transpose, vecMul_transpose,
        sub_dotProduct, sub_dotProduct, hperp, hperp]

private lemma energy_test (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (z : ℂ) (x y : n → ℂ) :
    star x ⬝ᵥ (energyMatrix C₁ C₂ z *ᵥ y) =
      z * (star (C₁ *ᵥ x) ⬝ᵥ (C₁ *ᵥ y)) +
      z⁻¹ * (star (C₂ *ᵥ x) ⬝ᵥ (C₂ *ᵥ y)) := by
  simp only [energyMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec (star x),
    ← Matrix.star_mulVec, ← Matrix.star_mulVec]

private lemma residual_estimate {m : Type*} [Fintype m]
    {z : ℂ} {ν M : ℝ} (hz : 0 < z.re) (hM : ‖z‖ ^ 2 ≤ M * ν * z.re)
    (x y : m → ℂ) :
    2 * ‖z * (star x ⬝ᵥ y)‖ ≤
      (z * (star y ⬝ᵥ y)).re + M * ((ν : ℂ) * (star x ⬝ᵥ x)).re := by
  let v (u : m → ℂ) : EuclideanSpace ℂ m := WithLp.toLp 2 u
  have hinner (u w : m → ℂ) : star u ⬝ᵥ w = inner ℂ (v u) (v w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hself (u : m → ℂ) : star u ⬝ᵥ u = ((‖v u‖ ^ 2 : ℝ) : ℂ) := by
    rw [hinner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [hself x, hself y, hinner, norm_mul, Complex.mul_re, Complex.mul_re]
  simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ 2 * (‖z‖ * (‖v x‖ * ‖v y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_inner_le_norm _ _) (norm_nonneg _)) (by norm_num)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ hz
      nlinarith only [sq_nonneg (z.re * ‖v y‖ - ‖z‖ * ‖v x‖),
        mul_le_mul_of_nonneg_right hM (sq_nonneg ‖v x‖)]

/-- A bound for the two scalar coefficients, independent of the matrices
and of their dimensions. -/
theorem exists_residual_bound {ν : ℝ} (hν : 0 < ν) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ K,
      ‖z‖ ^ 2 ≤ M * ν * z.re ∧ ‖z⁻¹‖ ^ 2 ≤ M * ν⁻¹ * z⁻¹.re := by
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < z.re := hsub hz
  have hn (z : ℂ) (hz : z ∈ K) : z ≠ 0 := by
    intro h
    simpa [h] using hpos z hz
  have hi (z : ℂ) (hz : z ∈ K) : 0 < z⁻¹.re := by
    rw [inv_re]
    exact div_pos (hpos z hz) (normSq_pos.mpr (hn z hz))
  have hc : ContinuousOn (fun z : ℂ => z⁻¹) K := continuousOn_id.inv₀ hn
  have h₁ : ContinuousOn (fun z : ℂ => ‖z‖ ^ 2 / (ν * z.re)) K :=
    (continuousOn_id.norm.pow 2).div (continuousOn_const.mul continuous_re.continuousOn)
      (fun z hz => (mul_pos hν (hpos z hz)).ne')
  have h₂ : ContinuousOn (fun z : ℂ => ‖z⁻¹‖ ^ 2 / (ν⁻¹ * z⁻¹.re)) K :=
    (hc.norm.pow 2).div (continuousOn_const.mul (continuous_re.comp_continuousOn hc))
      (fun z hz => (mul_pos (inv_pos.mpr hν) (hi z hz)).ne')
  obtain ⟨M, hM⟩ := hK.bddAbove_image h₁
  obtain ⟨N, hN⟩ := hK.bddAbove_image h₂
  refine ⟨max 1 (max M N), le_max_left _ _, fun z hz => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact ⟨(div_le_iff₀ (mul_pos hν (hpos z hz))).1
    ((hM ⟨z, hz, rfl⟩).trans ((le_max_left M N).trans (le_max_right _ _))),
    (div_le_iff₀ (mul_pos (inv_pos.mpr hν) (hi z hz))).1
    ((hN ⟨z, hz, rfl⟩).trans ((le_max_right M N).trans (le_max_right _ _)))⟩

/-- The quadratic estimate of Lemma 6.10 for the finite-dimensional
normal equation. The same constant works for every choice of matrices. -/
theorem realDatumForm_le (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {ν M : ℝ} {z : ℂ} (hν : 0 < ν) (hz : z ∈ rightHalfPlane)
    (hM : ‖z‖ ^ 2 ≤ M * ν * z.re) (hM' : ‖z⁻¹‖ ^ 2 ≤ M * ν⁻¹ * z⁻¹.re)
    (P : d → ℝ) :
    ‖realDatumForm (coarseMatrix B D C₁ C₂ z) P‖ ≤
      M * (realDatumForm (coarseMatrix B D C₁ C₂ ν) P).re := by
  let Y (u : ℂ) := responseMatrix B D C₁ C₂ u *ᵥ fun i => (P i : ℂ)
  let F (u : ℂ) := realDatumForm (coarseMatrix B D C₁ C₂ u) P
  have he (u : ℂ) (hu : u ∈ rightHalfPlane) (w : ℂ) :
      F u = u * (star (C₁ *ᵥ Y w) ⬝ᵥ (C₁ *ᵥ Y u)) +
        u⁻¹ * (star (C₂ *ᵥ Y w) ⬝ᵥ (C₂ *ᵥ Y u)) :=
    (test_response B D C₁ C₂ hB hKill hu w P).trans (energy_test _ _ _ _ _)
  have hi : 0 < z⁻¹.re := by
    rw [inv_re]
    exact div_pos hz (normSq_pos.mpr (by intro h; subst z; exact lt_irrefl (0 : ℝ) hz))
  have h : 2 * ‖F z‖ ≤ (F z).re + M * (F ν).re := by
    conv_lhs => rw [he z hz ν]
    rw [he z hz z, he ν hν ν, ← ofReal_inv, add_re, add_re]
    have h₁ := residual_estimate hz hM (C₁ *ᵥ Y ν) (C₁ *ᵥ Y z)
    have h₂ := residual_estimate hi hM' (C₂ *ᵥ Y ν) (C₂ *ᵥ Y z)
    linarith only [h₁, h₂, norm_add_le
      (z * (star (C₁ *ᵥ Y ν) ⬝ᵥ (C₁ *ᵥ Y z)))
      (z⁻¹ * (star (C₂ *ᵥ Y ν) ⬝ᵥ (C₂ *ᵥ Y z)))]
  change ‖F z‖ ≤ M * (F ν).re
  linarith only [h, re_le_norm (F z)]

end
end SquareIce.Analysis.ComplexCellContinuation
