import SquareIce.Analysis.Normalization.ScaleComparison

/-! # Scale bounds for the massive problem -/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Real

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- At the scales of Proposition 6.6 we have the required bounds both at
the side length and one lattice spacing beyond it. -/
theorem exists_planar_massive_scale_bounds {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (x : ℕ) (hx : a + 1 ≤ (x : ℝ)) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} {s d : ℝ},
      let r : ℕ := 3 ^ k
      let R := (2 : ℝ) ^ n
      K⁻¹ * Real.sqrt (Real.log r) ≤ s →
      K⁻¹ * s ^ x ≤ R / r → R / r ≤ K * s ^ x →
      d ≤ K * s ^ (-(1/2) : ℝ) →
      1 ≤ s ∧ d ≤ 1 ∧ 1 ≤ R ∧ 1 + Real.log (2 + R) ≤ C * s ^ 2 ∧
      ∀ l : ℕ, r ≤ l → l ≤ r + 1 →
        4 ≤ (l : ℝ) ∧ (l : ℝ) ≤ R / 16 ∧
        5 + Real.logb 2 (2 + (l : ℝ) ^ 2) ≤ C * s ^ 2 ∧ (l : ℝ) / R ≤ 10 * s ^ (-a) := by
  let S := max 1 (max (K ^ 2) (32 * K))
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₃ := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  obtain ⟨j, hj⟩ := exists_nat_gt ((K * S) ^ 2 / Real.log 3)
  let C₀ := 1 + Real.log 3 + K + (x : ℝ) + K ^ 2
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  let C := C₀ + 5 + 2 * C₀ / Real.log 2
  have hC : C₀ ≤ C := by dsimp only [C]; linarith only [show 0 < 2 * C₀ / Real.log 2 by positivity]
  refine ⟨C, hC₀.trans_le hC, max 2 j, ?_⟩
  intro k hk n s d r R hs hlo hhi hd
  obtain ⟨hk, hjk⟩ := max_le_iff.mp hk
  have hr : (r : ℝ) = 3 ^ k := by simp [r]
  have hr₄ : 4 ≤ (r : ℝ) := by
    rw [hr]
    exact (by norm_num : (4 : ℝ) ≤ 3 ^ (2 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hr₁ : 1 ≤ (r : ℝ) := by linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hR₀ := zero_lt_one.trans_le hR
  have hsize : (K * S) ^ 2 ≤ Real.log r := by
    rw [hr, Real.log_pow]
    exact (div_le_iff₀ h₃).mp (hj.le.trans (by exact_mod_cast hjk))
  rw [inv_mul_eq_div, div_le_iff₀ hK] at hs
  have hSs : S ≤ s := le_of_mul_le_mul_left
    ((Real.le_sqrt_of_sq_le hsize).trans (hs.trans_eq (mul_comm _ _))) hK
  obtain ⟨h₁, hKs, h₃₂⟩ := (show 1 ≤ s ∧ K ^ 2 ≤ s ∧ 32 * K ≤ s by
    simpa only [S, max_le_iff] using hSs)
  have hs₀ := zero_lt_one.trans_le h₁
  have hsq : 1 ≤ s ^ 2 := one_le_pow₀ h₁
  have hsr : Real.log r ≤ K ^ 2 * s ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (Real.log_nonneg hr₁), mul_pow, mul_comm] at h
    exact h
  rw [Real.rpow_neg hs₀.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hd
  have hd₁ := hd.trans ((div_le_one (Real.sqrt_pos.2 hs₀)).2 (Real.le_sqrt_of_sq_le hKs))
  have hbig : 1 + Real.log (2 + R) ≤ C₀ * s ^ 2 := by
    have he := (div_le_iff₀ hr₀).mp hhi
    have hg : 2 + R ≤ 3 * (K * s ^ x * r) := by linarith only [hR, he]
    have hg' := Real.log_le_log (by positivity) hg
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) hr₀.ne',
      Real.log_mul hK.ne' (by positivity), Real.log_pow] at hg'
    have hl : Real.log s ≤ s ^ 2 := by
      nlinarith only [Real.log_le_sub_one_of_pos hs₀, h₁]
    dsimp only [C₀]
    linarith only [hg', hsr, Real.log_le_sub_one_of_pos hK,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg x),
      le_mul_of_one_le_right (show 0 ≤ 1 + Real.log 3 + K by positivity) hsq]
  refine ⟨h₁, hd₁, hR, hbig.trans (mul_le_mul_of_nonneg_right hC (by positivity)), ?_⟩
  intro l hrl hlr
  have hl₄ := hr₄.trans (show (r : ℝ) ≤ l by exact_mod_cast hrl)
  have hl₂ : (l : ℝ) ≤ 2 * r := by
    have : (l : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hlr
    linarith
  have hsa : 1 ≤ s ^ a := Real.one_le_rpow h₁ ha.le
  have hpow : s * s ^ a ≤ s ^ x := by
    simpa only [Real.rpow_add hs₀, Real.rpow_natCast, Real.rpow_one, mul_comm] using
      Real.rpow_le_rpow_of_exponent_le h₁ hx
  rw [inv_mul_eq_div, div_le_div_iff₀ hK hr₀] at hlo
  have hprod : (l : ℝ) * 16 * s ^ a ≤ R := by
    apply le_of_mul_le_mul_right _ hK
    calc
      _ ≤ (2 * r : ℝ) * 16 * s ^ a * K := by gcongr
      _ = 32 * K * s ^ a * r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h₃₂ (by positivity)).trans hpow) hr₀.le).trans hlo
  have hlR : (l : ℝ) * 16 ≤ R :=
    (le_mul_of_one_le_right (by positivity) hsa).trans hprod
  refine ⟨hl₄, (le_div_iff₀ (by norm_num)).mpr hlR, ?_, ?_⟩
  · have hl : (l : ℝ) ≤ R := by linarith only [hlR, hl₄]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 + (l : ℝ) ^ 2)
      (show 2 + (l : ℝ) ^ 2 ≤ (2 + R) ^ 2 by
        nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2, hR])
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    have hb : Real.logb 2 (2 + (l : ℝ) ^ 2) ≤ 2 * C₀ / Real.log 2 * s ^ 2 := by
      rw [Real.logb, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h₂]
      linarith only [hlog, hbig]
    dsimp only [C]
    linarith only [hb, hsq, mul_nonneg hC₀.le (sq_nonneg s)]
  · rw [Real.rpow_neg hs₀.le, ← div_eq_mul_inv, div_le_div_iff₀ hR₀ (by positivity)]
    linarith only [hprod, hR]

end
end SquareIce.FiniteCell.ShortInterval
