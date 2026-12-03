import SquareIce.Analysis.O3ActualCeldec

/-!
# Uniform scale and error constants for fixed-cutoff `celdec`

The outer exponent is selected once from `C₀`.  The returned `θ` is strictly
below one, and the returned `C` dominates both the normalized-contraction
remainder and the scale coefficient required by the flattened partitions.
-/

namespace SquareIce.O3CeldecParameters

open scoped BigOperators InnerProductSpace ENNReal

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- The geometric coefficient in the one-scale error. -/
noncomputable def A (C₀ : ℝ) : ℝ := 200 * Real.sqrt (8 * C₀) + 64

/-- A lower bound for the fixed outer triadic factor. -/
noncomputable def outerLower (C₀ : ℝ) : ℝ := max 128 (32 * A C₀)

private theorem outerLower_one_le (C₀ : ℝ) : 1 ≤ outerLower C₀ := by
  unfold outerLower
  exact (by norm_num : (1 : ℝ) ≤ 128).trans (le_max_left _ _)

/-- A fixed triadic exponent, chosen from `C₀` alone. -/
noncomputable def b0 (C₀ : ℝ) : ℕ :=
  Classical.choose (Analysis.CutoffComparison.exists_power_rounding
    (b := (3 : ℝ)) (x := outerLower C₀) (by norm_num) (outerLower_one_le C₀))

private theorem b0_spec (C₀ : ℝ) :
    outerLower C₀ ≤ (3 : ℝ) ^ b0 C₀ ∧
      (3 : ℝ) ^ b0 C₀ < 3 * outerLower C₀ :=
  Classical.choose_spec (Analysis.CutoffComparison.exists_power_rounding
    (b := (3 : ℝ)) (x := outerLower C₀) (by norm_num) (outerLower_one_le C₀))

/-- The fixed outer exponent is positive and supplies both numerical bounds
used by `hsmall` and `hd`. -/
theorem b0_bounds (C₀ : ℝ) :
    1 ≤ b0 C₀ ∧ (128 : ℝ) ≤ (3 : ℝ) ^ b0 C₀ ∧
      32 * A C₀ ≤ (3 : ℝ) ^ b0 C₀ := by
  have hs := b0_spec C₀
  have h128 : (128 : ℝ) ≤ (3 : ℝ) ^ b0 C₀ :=
    (le_max_left 128 (32 * A C₀)).trans hs.1
  have hA : 32 * A C₀ ≤ (3 : ℝ) ^ b0 C₀ :=
    (le_max_right 128 (32 * A C₀)).trans hs.1
  have hb : 1 ≤ b0 C₀ := by
    by_contra h
    have hz : b0 C₀ = 0 := by omega
    rw [hz] at h128
    norm_num at h128
  exact ⟨hb, h128, hA⟩

/-- The `a` coefficient from the normalized one-scale contraction. -/
noncomputable def a (C₀ : ℝ) : ℝ := 1600 * Real.sqrt (8 * C₀)

/-- The fixed predecessor coefficient. -/
noncomputable def K (C₀ : ℝ) : ℝ := 16 + a C₀ ^ 2 * C₀ / 2

/-- The normalized denominator at the selected outer factor. -/
noncomputable def den (C₀ : ℝ) : ℝ :=
  K C₀ + 1 / 2 - 4 * A C₀ / (3 : ℝ) ^ b0 C₀

/-- The fixed contraction factor. -/
noncomputable def theta (C₀ : ℝ) : ℝ := K C₀ / den C₀

/-- The error coefficient before adding the scale budget. -/
noncomputable def baseC (C₀ : ℝ) : ℝ :=
  (a C₀ ^ 2 / 2 + 16 * A C₀ + 32) / den C₀

/-- The final uniform constant, also large enough for the manuscript's
intermediate-scale condition. -/
noncomputable def C (C₀ : ℝ) : ℝ := baseC C₀ + (Real.sqrt (2 * C₀))⁻¹

private theorem A_pos {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < A C₀ := by
  unfold A
  positivity

private theorem outerPower_pos (C₀ : ℝ) : 0 < (3 : ℝ) ^ b0 C₀ := by positivity

private theorem den_ge_three_eighths {C₀ : ℝ} (hC₀ : 0 < C₀) :
    K C₀ + 3 / 8 ≤ den C₀ := by
  obtain ⟨_hb, h128, hN⟩ := b0_bounds C₀
  have hNp := outerPower_pos C₀
  have hfrac : 4 * A C₀ / (3 : ℝ) ^ b0 C₀ ≤ 1 / 8 := by
    apply (div_le_iff₀ hNp).2
    nlinarith
  have hK : 16 ≤ K C₀ := by
    have hnon : 0 ≤ a C₀ ^ 2 * C₀ / 2 := by unfold a; positivity
    unfold K
    linarith
  unfold den
  linarith

theorem den_pos {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < den C₀ := by
  have h := den_ge_three_eighths hC₀
  have hK : 0 < K C₀ := by
    have hnon : 0 ≤ a C₀ ^ 2 * C₀ / 2 := by unfold a; positivity
    unfold K
    linarith
  norm_num at h ⊢
  linarith

theorem theta_mem {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < theta C₀ ∧ theta C₀ < 1 := by
  have hd := den_pos hC₀
  have hK : 0 < K C₀ := by
    unfold K a
    positivity
  have hKl : K C₀ < den C₀ := by
    have hge := den_ge_three_eighths hC₀
    linarith
  unfold theta
  exact ⟨div_pos hK hd, (div_lt_iff₀ hd).2 (by simpa only [one_mul] using hKl)⟩

theorem baseC_nonneg {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 ≤ baseC C₀ := by
  unfold baseC a A
  exact div_nonneg (by positivity) (den_pos hC₀).le

theorem C_pos {C₀ : ℝ} (hC₀ : 0 < C₀) : 0 < C C₀ := by
  have hbase := baseC_nonneg hC₀
  have hroot : 0 < Real.sqrt (2 * C₀) := Real.sqrt_pos.2 (by positivity)
  unfold C
  positivity

/-- The final constant satisfies the coefficient needed in
`3^(m-a) ≥ C*s/ν`. -/
theorem one_le_C_mul_sqrt {C₀ : ℝ} (hC₀ : 0 < C₀) :
    1 ≤ C C₀ * Real.sqrt (2 * C₀) := by
  have hroot : 0 < Real.sqrt (2 * C₀) := Real.sqrt_pos.2 (by positivity)
  have hbase := baseC_nonneg hC₀
  have hprod : C C₀ * Real.sqrt (2 * C₀) =
      baseC C₀ * Real.sqrt (2 * C₀) + 1 := by
    unfold C
    field_simp
  rw [hprod]
  nlinarith [mul_nonneg hbase hroot.le]

/-- The actual ratio at fixed outer factor is the reciprocal outer side. -/
theorem nested_ratio_eq_inv (M k : ℕ) (hM : 0 < M) (hk : 0 < k) (C₀ : ℝ) :
    (((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ)) =
      (((3 ^ b0 C₀ : ℕ) : ℝ))⁻¹ := by
  have hN : 0 < (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 3) (b0 C₀)
  have hR : 0 < ((M * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hM hk
  push_cast
  field_simp

/-- The numerical cutoff premise at the selected fixed outer factor. -/
theorem hsmall_at_b0 (M k : ℕ) (hM : 0 < M) (hk : 0 < k)
    {C₀ : ℝ} :
    32 * ((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ) ≤ 1 / 4 := by
  have hratio : ((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ) =
      (((3 ^ b0 C₀ : ℕ) : ℝ))⁻¹ := nested_ratio_eq_inv M k hM hk C₀
  rw [show 32 * ((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ) =
    32 * (((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ)) by ring,
    hratio]
  have hNp : 0 < (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 3) (b0 C₀)
  have h128real : (128 : ℝ) ≤ (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    have h := (b0_bounds C₀).2.1
    exact_mod_cast h
  rw [show 32 * (((3 ^ b0 C₀ : ℕ) : ℝ))⁻¹ =
    32 / (((3 ^ b0 C₀ : ℕ) : ℝ)) by ring]
  apply (div_le_iff₀ hNp).2
  nlinarith

/-- The strict small-ratio premise at the selected fixed outer factor. -/
theorem hd_at_b0 (M k : ℕ) (hM : 0 < M) (hk : 0 < k)
    {C₀ : ℝ} :
    4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / (((3 ^ b0 C₀ : ℕ) * (M * k) : ℕ) : ℝ)) < 1 / 2 := by
  have hratio := nested_ratio_eq_inv M k hM hk C₀
  rw [hratio]
  have hNp : 0 < (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 3) (b0 C₀)
  have hNreal : 32 * A C₀ ≤ (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    have h := (b0_bounds C₀).2.2
    exact_mod_cast h
  have hfrac : 4 * A C₀ / (((3 ^ b0 C₀ : ℕ) : ℝ)) ≤ 1 / 8 := by
    apply (div_le_iff₀ hNp).2
    nlinarith
  change 4 * A C₀ * (((3 ^ b0 C₀ : ℕ) : ℝ))⁻¹ < 1 / 2
  rw [show 4 * A C₀ * (((3 ^ b0 C₀ : ℕ) : ℝ))⁻¹ =
    4 * A C₀ / (((3 ^ b0 C₀ : ℕ) : ℝ)) by ring]
  linarith

/-- The manuscript ratio `M ≥ C*s/ν` implies the exact local nested scale
inequality.  The proof squares the positive reciprocal-root estimate and
uses `ν ≤ s` to retain a factor at least one. -/
theorem nested_local_scale_of_ratio
    (M k : ℕ)
    {ν s C₀ C : ℝ} (hν : 0 < ν) (hs : ν ≤ s) (hC₀ : 0 < C₀)
    (hroot : 1 ≤ C * Real.sqrt (2 * C₀))
    (hratio : C * (s / ν) ≤ (M : ℝ)) :
    (k : ℝ) ≤ Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ) := by
  have hs0 : 0 < s := hν.trans_le hs
  let ρ := s / ν
  let α := Real.sqrt (2 * C₀ * ν / s)
  have hρ : 1 ≤ ρ := by
    dsimp only [ρ]
    exact (le_div_iff₀ hν).2 (by simpa only [one_mul] using hs)
  have hρ0 : 0 < ρ := by linarith
  have hα0 : 0 < α := by
    dsimp only [α]
    exact Real.sqrt_pos.2 (by positivity)
  have hαsq : α ^ 2 = 2 * C₀ * ν / s := by
    dsimp only [α]
    exact Real.sq_sqrt (by positivity)
  have hαρ : α ^ 2 * ρ = 2 * C₀ := by
    rw [hαsq]
    dsimp only [ρ]
    field_simp
  have hroot0 : 0 ≤ C * Real.sqrt (2 * C₀) := by linarith
  have hrootSq : 1 ≤ C ^ 2 * (2 * C₀) := by
    have hsq : 1 ≤ (C * Real.sqrt (2 * C₀)) ^ 2 :=
      by simpa only [one_pow] using (sq_le_sq₀ (by norm_num) hroot0).2 hroot
    have hsroot : (Real.sqrt (2 * C₀)) ^ 2 = 2 * C₀ :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, hsroot] at hsq
    exact hsq
  have hC₀root : 0 < Real.sqrt (2 * C₀) := Real.sqrt_pos.2 (by positivity)
  have hCpos : 0 < C := by
    by_contra h
    have hC : C ≤ 0 := le_of_not_gt h
    have : C * Real.sqrt (2 * C₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hC₀root.le
    linarith
  have hCρ : 0 ≤ C * ρ := by positivity
  have hMreal : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMlower : (C * ρ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    exact (sq_le_sq₀ hCρ hMreal).2 hratio
  have hrootTerm : 0 ≤ ρ * (C ^ 2 * (2 * C₀) - 1) := by
    exact mul_nonneg hρ0.le (by linarith)
  have hid : (α * (M : ℝ)) ^ 2 =
      α ^ 2 * ((M : ℝ) ^ 2 - (C * ρ) ^ 2) +
        ρ * (C ^ 2 * (2 * C₀) - 1) + ρ := by
    have hmul := congrArg (fun x : ℝ => C ^ 2 * ρ * x) hαρ
    nlinarith [hmul]
  have hxSq : 1 ≤ (α * (M : ℝ)) ^ 2 := by
    rw [hid]
    have hfirst : 0 ≤ α ^ 2 * ((M : ℝ) ^ 2 - (C * ρ) ^ 2) := by
      exact mul_nonneg (sq_nonneg α) (by linarith)
    nlinarith
  have hx : 1 ≤ α * (M : ℝ) := by
    have hx0 : 0 ≤ α * (M : ℝ) := mul_nonneg hα0.le hMreal
    exact (sq_le_sq₀ (by norm_num) hx0).1 (by simpa only [one_pow] using hxSq)
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hxk := mul_le_mul_of_nonneg_right hx hk0
  calc
    (k : ℝ) = 1 * (k : ℝ) := by ring
    _ ≤ (α * (M : ℝ)) * (k : ℝ) := hxk
    _ = Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ) := by
      dsimp only [α]
      push_cast
      ring

end

end SquareIce.O3CeldecParameters
