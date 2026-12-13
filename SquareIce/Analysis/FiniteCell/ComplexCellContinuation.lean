/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.CellResponse
import SquareIce.Analysis.FiniteCell.JoukowskiTwoConstants

/-!
# Holomorphic continuation of the finite cell normal equations

The two residual matrices split the cell energy into its potential and flux
parts. We extend precisely that finite-dimensional form, with the same `z`
and `z⁻¹` coefficients as in Step 3 of `qrate`. A real column-basis matrix
describes the zero-boundary variation space. The continuation is written
using the literal nonsingular matrix inverse, rather than by postulating an
analytic coarse response or a bound on that response.
-/

open Set Function Matrix Complex
open scoped Topology BigOperators ComplexOrder

set_option maxHeartbeats 800000

namespace SquareIce.Analysis.ComplexCellContinuation

noncomputable section

/-- The open right complex half-plane, where both `z` and `z⁻¹` have
positive real part. -/
def rightHalfPlane : Set ℂ := {z | 0 < z.re}

/-- Scalar embedding of a real matrix into a complex matrix. -/
def ofRealMatrix {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map Complex.ofReal

variable {r₁ r₂ n k d : Type*} [Fintype r₁] [Fintype r₂] [Fintype n]
  [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]

/-- The continued cell energy matrix. -/
def energyMatrix (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) (z : ℂ) :
    Matrix n n ℂ :=
  z • (C₁ᴴ * C₁) + z⁻¹ • (C₂ᴴ * C₂)

/-- Gram matrix of the continued form on the chosen variation columns. -/
def variationMatrix (B : Matrix n k ℝ) (C₁ : Matrix r₁ n ℂ)
    (C₂ : Matrix r₂ n ℂ) (z : ℂ) : Matrix k k ℂ :=
  (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * ofRealMatrix B

/-- The literal normal-equation formula `D - B (B* E_z B)⁻¹ B* E_z D`. -/
def responseMatrix (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) (z : ℂ) : Matrix n d ℂ :=
  ofRealMatrix D - ofRealMatrix B * (variationMatrix B C₁ C₂ z)⁻¹ *
    ((ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * ofRealMatrix D)

/-- The bilinear coarse matrix. No response factor is conjugated, so this is
holomorphic rather than merely real analytic in `z`. -/
def coarseMatrix (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) (z : ℂ) : Matrix d d ℂ :=
  (responseMatrix B D C₁ C₂ z)ᵀ * energyMatrix C₁ C₂ z *
    responseMatrix B D C₁ C₂ z

@[simp] private lemma ofRealMatrix_apply {m n : Type*} (A : Matrix m n ℝ)
    (i : m) (j : n) : ofRealMatrix A i j = (A i j : ℂ) := rfl

private lemma ofRealMatrix_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (ofRealMatrix A)ᴴ = (ofRealMatrix A)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma star_dot_gram {m n : Type*} [Fintype m] [Fintype n]
    (C : Matrix m n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Cᴴ * C) *ᵥ v) = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
  rw [dotProduct_mulVec, ← vecMul_vecMul, ← star_mulVec, dotProduct_mulVec]

private lemma star_dot_conjTranspose_mul_mul {m n : Type*}
    [Fintype m] [Fintype n] (B : Matrix m n ℂ)
    (A : Matrix m m ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Bᴴ * A * B) *ᵥ x) =
      star (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) := by
  rw [Matrix.mul_assoc, dotProduct_mulVec, ← vecMul_vecMul, ← star_mulVec,
    dotProduct_mulVec, ← vecMul_vecMul, ← dotProduct_mulVec]

omit [DecidableEq k] in
private lemma variation_quadratic [DecidableEq k] (B : Matrix n k ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) (z : ℂ) (x : k → ℂ) :
    star x ⬝ᵥ (variationMatrix B C₁ C₂ z *ᵥ x) =
      z * (star (C₁ *ᵥ (ofRealMatrix B *ᵥ x)) ⬝ᵥ
        (C₁ *ᵥ (ofRealMatrix B *ᵥ x))) +
      z⁻¹ * (star (C₂ *ᵥ (ofRealMatrix B *ᵥ x)) ⬝ᵥ
        (C₂ *ᵥ (ofRealMatrix B *ᵥ x))) := by
  simp only [variationMatrix, energyMatrix, Matrix.mul_add, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [star_dot_conjTranspose_mul_mul, star_dot_conjTranspose_mul_mul,
    star_dot_gram, star_dot_gram]

private lemma inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

/-- Positivity of the Hermitian real part on variation coordinates. -/
lemma variation_quadratic_re_pos (B : Matrix n k ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : 0 < z.re) {x : k → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (variationMatrix B C₁ C₂ z *ᵥ x)).re := by
  let v := ofRealMatrix B *ᵥ x
  have hv : v ≠ 0 := by
    intro h
    apply hx
    apply hB
    simpa [v] using h
  let q₁ := star (C₁ *ᵥ v) ⬝ᵥ (C₁ *ᵥ v)
  let q₂ := star (C₂ *ᵥ v) ⬝ᵥ (C₂ *ᵥ v)
  have hq₁ : 0 ≤ q₁ := dotProduct_star_self_nonneg _
  have hq₂ : 0 ≤ q₂ := dotProduct_star_self_nonneg _
  have hq₁im : q₁.im = 0 := (Complex.nonneg_iff.mp hq₁).2.symm
  have hq₂im : q₂.im = 0 := (Complex.nonneg_iff.mp hq₂).2.symm
  have hpos₁ : C₁ *ᵥ v ≠ 0 → 0 < q₁.re := by
    intro h
    exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr h)).1
  have hpos₂ : C₂ *ᵥ v ≠ 0 → 0 < q₂.re := by
    intro h
    exact (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr h)).1
  have hqpos : 0 < z.re * q₁.re + z⁻¹.re * q₂.re := by
    by_cases h₁ : C₁ *ᵥ v = 0
    · have h₂ : C₂ *ᵥ v ≠ 0 := by
        intro h₂
        exact hv (hKill v h₁ h₂)
      have hq₂' := hpos₂ h₂
      have hq₁' : q₁.re = 0 := by simp [q₁, h₁]
      have hinv := inv_re_pos hz
      have hq₁nonneg := (Complex.nonneg_iff.mp hq₁).1
      nlinarith
    · have hq₁' := hpos₁ h₁
      have hq₂nonneg := (Complex.nonneg_iff.mp hq₂).1
      have hinv := inv_re_pos hz
      nlinarith [mul_nonneg (inv_re_pos hz).le hq₂nonneg]
  rw [variation_quadratic]
  change 0 < (z * q₁ + z⁻¹ * q₂).re
  rw [Complex.add_re, Complex.mul_re, Complex.mul_re, hq₁im, hq₂im]
  simp only [mul_zero, sub_zero]
  exact hqpos

/-- The literal normal matrix is invertible throughout the right half-plane. -/
theorem variationMatrix_isUnit (B : Matrix n k ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) : IsUnit (variationMatrix B C₁ C₂ z) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hzero : variationMatrix B C₁ C₂ z *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  by_contra hne
  have hpos := variation_quadratic_re_pos B C₁ C₂ hB hKill hz
    (sub_ne_zero.mpr hne)
  rw [hzero, dotProduct_zero] at hpos
  simp at hpos

private lemma differentiableOn_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {F : ℂ → Matrix m n ℂ} {s : Set ℂ} :
    DifferentiableOn ℂ F s ↔
      ∀ i j, DifferentiableOn ℂ (fun z => F z i j) s := by
  have h₁ : DifferentiableOn ℂ F s →
      ∀ i, DifferentiableOn ℂ (fun z => F z i) s :=
    (differentiableOn_pi (𝕜 := ℂ) (Φ := F)).mp
  have h₂ : (∀ i, DifferentiableOn ℂ (fun z => F z i) s) →
      DifferentiableOn ℂ F s :=
    (differentiableOn_pi (𝕜 := ℂ) (Φ := F)).mpr
  constructor
  · intro h i j
    exact (differentiableOn_pi (𝕜 := ℂ) (Φ := fun z => F z i)).mp (h₁ h i) j
  · intro h
    apply h₂
    intro i
    exact (differentiableOn_pi (𝕜 := ℂ) (Φ := fun z => F z i)).mpr (h i)

private lemma matrix_const_differentiableOn {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (s : Set ℂ) : DifferentiableOn ℂ (fun _ => A) s := by
  rw [differentiableOn_matrix_iff]
  exact fun _ _ => differentiableOn_const _

private lemma matrix_add_differentiableOn {m n : Type*} [Fintype m] [Fintype n]
    {s : Set ℂ}
    {F G : ℂ → Matrix m n ℂ} (hF : DifferentiableOn ℂ F s)
    (hG : DifferentiableOn ℂ G s) :
    DifferentiableOn ℂ (fun z => F z + G z) s := by
  rw [differentiableOn_matrix_iff] at hF hG ⊢
  intro i j
  fun_prop (disch := assumption)

private lemma matrix_sub_differentiableOn {m n : Type*} [Fintype m] [Fintype n]
    {s : Set ℂ}
    {F G : ℂ → Matrix m n ℂ} (hF : DifferentiableOn ℂ F s)
    (hG : DifferentiableOn ℂ G s) :
    DifferentiableOn ℂ (fun z => F z - G z) s := by
  rw [differentiableOn_matrix_iff] at hF hG ⊢
  exact fun i j => (hF i j).sub (hG i j)

private lemma matrix_smul_differentiableOn {m n : Type*} [Fintype m] [Fintype n]
    {s : Set ℂ}
    {a : ℂ → ℂ} {F : ℂ → Matrix m n ℂ} (ha : DifferentiableOn ℂ a s)
    (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z => a z • F z) s := by
  rw [differentiableOn_matrix_iff] at hF ⊢
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fun_prop (disch := assumption)

private lemma matrix_mul_differentiableOn {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l]
    {s : Set ℂ} {F : ℂ → Matrix m n ℂ} {G : ℂ → Matrix n l ℂ}
    (hF : DifferentiableOn ℂ F s) (hG : DifferentiableOn ℂ G s) :
    DifferentiableOn ℂ (fun z => F z * G z) s := by
  rw [differentiableOn_matrix_iff] at hF hG ⊢
  intro i j
  simp only [Matrix.mul_apply]
  fun_prop (disch := aesop)

private lemma matrix_transpose_differentiableOn {m n : Type*} [Fintype m] [Fintype n]
    {s : Set ℂ}
    {F : ℂ → Matrix m n ℂ} (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z => (F z)ᵀ) s := by
  rw [differentiableOn_matrix_iff] at hF ⊢
  exact fun i j => hF j i

private lemma matrix_det_differentiableOn {n : Type*} [Fintype n]
    [DecidableEq n] {s : Set ℂ} {F : ℂ → Matrix n n ℂ}
    (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun z => (F z).det) s := by
  rw [differentiableOn_matrix_iff] at hF
  simp only [Matrix.det_apply]
  fun_prop (disch := aesop)

private lemma matrix_inv_differentiableOn {n : Type*} [Fintype n]
    [DecidableEq n] {s : Set ℂ} {F : ℂ → Matrix n n ℂ}
    (hF : DifferentiableOn ℂ F s) (hUnit : ∀ z ∈ s, IsUnit (F z)) :
    DifferentiableOn ℂ (fun z => (F z)⁻¹) s := by
  have hdet : DifferentiableOn ℂ (fun z => (F z).det) s :=
    matrix_det_differentiableOn hF
  have hdetne : ∀ z ∈ s, (F z).det ≠ 0 := fun z hz =>
    ((F z).isUnit_iff_isUnit_det.mp (hUnit z hz)).ne_zero
  rw [differentiableOn_matrix_iff]
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  have hAdj : DifferentiableOn ℂ
      (fun z => ((F z).updateRow j (Pi.single i 1)).det) s := by
    apply matrix_det_differentiableOn
    rw [differentiableOn_matrix_iff]
    intro a b
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableOn_const _
    · exact differentiableOn_matrix_iff.mp hF a b
  fun_prop (disch := aesop)

private lemma energyMatrix_differentiableOn (C₁ : Matrix r₁ n ℂ)
    (C₂ : Matrix r₂ n ℂ) :
    DifferentiableOn ℂ (energyMatrix C₁ C₂) rightHalfPlane := by
  unfold energyMatrix
  apply matrix_add_differentiableOn
  · exact matrix_smul_differentiableOn differentiableOn_id
      (matrix_const_differentiableOn _ _)
  · apply matrix_smul_differentiableOn _ (matrix_const_differentiableOn _ _)
    exact differentiableOn_inv.mono (fun z hz => by
      intro h
      subst z
      simp [rightHalfPlane] at hz)

omit [DecidableEq k] in
private lemma variationMatrix_differentiableOn [DecidableEq k] (B : Matrix n k ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ) :
    DifferentiableOn ℂ (variationMatrix B C₁ C₂) rightHalfPlane := by
  unfold variationMatrix
  exact matrix_mul_differentiableOn
    (matrix_mul_differentiableOn (matrix_const_differentiableOn _ _)
      (energyMatrix_differentiableOn C₁ C₂))
    (matrix_const_differentiableOn _ _)

omit [DecidableEq d] in
/-- The response is built from the holomorphic matrix inverse. -/
theorem responseMatrix_differentiableOn [DecidableEq d] (B : Matrix n k ℝ)
    (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0) :
    DifferentiableOn ℂ (responseMatrix B D C₁ C₂) rightHalfPlane := by
  have hV : DifferentiableOn ℂ (fun z => (variationMatrix B C₁ C₂ z)⁻¹)
      rightHalfPlane :=
    matrix_inv_differentiableOn (variationMatrix_differentiableOn B C₁ C₂)
      (fun z hz => variationMatrix_isUnit B C₁ C₂ hB hKill hz)
  unfold responseMatrix
  exact matrix_sub_differentiableOn (matrix_const_differentiableOn _ _)
    (matrix_mul_differentiableOn
      (matrix_mul_differentiableOn (matrix_const_differentiableOn _ _) hV)
      (matrix_mul_differentiableOn
        (matrix_mul_differentiableOn (matrix_const_differentiableOn _ _)
          (energyMatrix_differentiableOn C₁ C₂))
        (matrix_const_differentiableOn _ _)))

/-- The bilinear coarse cell matrix is holomorphic on the right half-plane. -/
theorem coarseMatrix_differentiableOn (B : Matrix n k ℝ)
    (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0) :
    DifferentiableOn ℂ (coarseMatrix B D C₁ C₂) rightHalfPlane := by
  unfold coarseMatrix
  exact matrix_mul_differentiableOn
    (matrix_mul_differentiableOn
      (matrix_transpose_differentiableOn
        (responseMatrix_differentiableOn B D C₁ C₂ hB hKill))
      (energyMatrix_differentiableOn C₁ C₂))
    (responseMatrix_differentiableOn B D C₁ C₂ hB hKill)

/-- Exact complex Euler equation for the response formula. -/
theorem normal_equation {r₁ r₂ n k d : Type*}
    [Fintype r₁] [Fintype r₂] [Fintype n] [Fintype k] [Fintype d]
    [DecidableEq k] [DecidableEq d]
    (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * responseMatrix B D C₁ C₂ z = 0 := by
  let V := variationMatrix B C₁ C₂ z
  have hunit : IsUnit V := variationMatrix_isUnit B C₁ C₂ hB hKill hz
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hunit
  have hinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  change (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z *
    (ofRealMatrix D - ofRealMatrix B * V⁻¹ *
      ((ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * ofRealMatrix D)) = 0
  calc
    _ = (ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z * ofRealMatrix D -
        V * (V⁻¹ * ((ofRealMatrix B)ᴴ * energyMatrix C₁ C₂ z *
          ofRealMatrix D)) := by
      dsimp only [V, variationMatrix]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, sub_self]

/-- Compact-uniform local boundedness of every continued coarse entry. -/
theorem coarseMatrix_boundedOn_compact (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane) (i j : d) :
    ∃ M : ℝ, ∀ z ∈ K, ‖coarseMatrix B D C₁ C₂ z i j‖ ≤ M := by
  have hdiff := coarseMatrix_differentiableOn B D C₁ C₂ hB hKill
  have hentry : ContinuousOn (fun z => coarseMatrix B D C₁ C₂ z i j) K :=
    ((differentiableOn_matrix_iff.mp hdiff i j).continuousOn).mono hsub
  obtain ⟨M, hM⟩ := hK.bddAbove_image hentry.norm
  exact ⟨M, fun z hz => hM ⟨z, hz, rfl⟩⟩

/-- A centered coarse matrix `C_z - I` remains holomorphic. -/
theorem coarseMatrix_sub_one_differentiableOn (B : Matrix n k ℝ)
    (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0) :
    DifferentiableOn ℂ (fun z => coarseMatrix B D C₁ C₂ z - (1 : Matrix d d ℂ))
      rightHalfPlane := by
  exact matrix_sub_differentiableOn
    (coarseMatrix_differentiableOn B D C₁ C₂ hB hKill)
    (matrix_const_differentiableOn _ _)

open SquareIce.Analysis.JoukowskiTwoConstants

/-- Every point of a Joukowski layer has real part at least
`c - L * (Q + 1)`.  On the radial layer we use `‖w‖ ≤ Q` and
`‖w⁻¹‖ ≤ 1`, including both signs of the real Joukowski image. -/
lemma joukowskiLayer_re_lower_bound {c L Q : ℝ} (hL : 0 ≤ L)
    {w : ℂ} (hw : w ∈ radialLayer Q) :
    c - L * (Q + 1) ≤ (joukowski c L w).re := by
  have hwQ : ‖w‖ ≤ Q := hw.2
  have hw1 : 1 ≤ ‖w‖ := hw.1
  have hQ : 0 ≤ Q := le_trans (norm_nonneg _) hwQ
  have hi : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw1
  have hwre : -Q ≤ w.re := by
    calc
      -Q ≤ -‖w‖ := neg_le_neg hwQ
      _ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  have hire : -1 ≤ w⁻¹.re := by
    calc
      -1 ≤ -‖w⁻¹‖ := neg_le_neg hi
      _ ≤ w⁻¹.re := neg_le_of_abs_le (Complex.abs_re_le_norm w⁻¹)
  simp only [joukowski, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hreal : w.re + w⁻¹.re ≥ -(Q + 1) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hreal hL]

/-- A strict positive half-plane margin puts the *closure* of the whole
Joukowski layer in the right half-plane. -/
theorem closure_joukowskiLayer_subset_rightHalfPlane {c L Q : ℝ}
    (hL : 0 ≤ L) (hmargin : 0 < c - L * (Q + 1)) :
    closure (joukowskiLayer c L Q) ⊆ rightHalfPlane := by
  let δ := c - L * (Q + 1)
  have hset : joukowskiLayer c L Q ⊆ {z : ℂ | δ ≤ z.re} := by
    rintro z ⟨w, hw, rfl⟩
    exact joukowskiLayer_re_lower_bound hL hw
  have hclosed : IsClosed {z : ℂ | δ ≤ z.re} := by
    exact isClosed_Ici.preimage Complex.continuous_re
  have hc : closure (joukowskiLayer c L Q) ⊆ {z : ℂ | δ ≤ z.re} :=
    closure_minimal hset hclosed
  intro z hz
  exact lt_of_lt_of_le hmargin (hc hz)

/-- The actual centered coarse continuation is ready for the existing
Joukowski--Hadamard left-return estimate.  Only the statistical outer/slit
bounds remain inputs; holomorphicity and closure containment are proved from
the cell normal equations and the explicit margin. -/
theorem coarseMatrix_sub_one_entry_norm_ofReal_left_le
    (B : Matrix n k ℝ) (D : Matrix n d ℝ)
    (C₁ : Matrix r₁ n ℂ) (C₂ : Matrix r₂ n ℂ)
    (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {c L ε M Q x : ℝ} (hL : 0 < L) (hmargin : 0 < c - L * (Q + 1))
    (hx : x < c - 2 * L) (hQ : joukowskiRadius ((c - x) / L) < Q)
    (i j : d)
    (hM : ∀ z ∈ joukowskiLayer c L Q,
      ‖(coarseMatrix B D C₁ C₂ z - (1 : Matrix d d ℂ)) i j‖ ≤ M)
    (hε : ∀ y ∈ focalSlit c L,
      ‖(coarseMatrix B D C₁ C₂ (y : ℂ) - (1 : Matrix d d ℂ)) i j‖ ≤ ε) :
    ‖(coarseMatrix B D C₁ C₂ (x : ℂ) - (1 : Matrix d d ℂ)) i j‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) := by
  let f : ℂ → ℂ := fun z =>
    (coarseMatrix B D C₁ C₂ z - (1 : Matrix d d ℂ)) i j
  have hdiffMatrix := coarseMatrix_sub_one_differentiableOn B D C₁ C₂ hB hKill
  have hdiff : DifferentiableOn ℂ f rightHalfPlane :=
    differentiableOn_matrix_iff.mp hdiffMatrix i j
  exact norm_ofReal_left_le_of_differentiableOn hL hx hQ
    (closure_joukowskiLayer_subset_rightHalfPlane hL.le hmargin) hdiff hM hε

end
end SquareIce.Analysis.ComplexCellContinuation
