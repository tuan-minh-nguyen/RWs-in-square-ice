import SquareIce.Analysis.Normalization.ScaleReset

/-! # The coefficient and defect after a long comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace SquareIce.FiniteCell.ScaleIteration

open Real

noncomputable section

theorem log_fourth_le {z : ℝ} (hz : 1 ≤ z) : log (z ^ 4) ≤ 4 * z := by
  rw [log_pow]
  norm_num
  linarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le hz)]

private theorem normalized_error_le {z ν h d : ℝ} (hz : 1 ≤ z) (hν : 1 ≤ ν)
    (hd : d ≤ (z ^ 2)⁻¹) (hl : 0 ≤ h) (hu : h ≤ 2 * z ^ 7) :
    d + h ^ 2 / (z ^ 4) ^ 4 + log (z ^ 4) / (ν * z ^ 4) ≤ 9 / z ^ 2 := by
  have hz₀ := zero_lt_one.trans_le hz
  have hν₀ := zero_lt_one.trans_le hν
  have hlog : log (z ^ 4) / (ν * z ^ 4) ≤ 4 / z ^ 2 := by
    calc
      _ ≤ 4 * z / (z ^ 4) := (div_le_div_of_nonneg_right (log_fourth_le hz) (by positivity : 0 ≤ ν * z ^ 4)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) hν))
      _ ≤ _ := by field_simp; exact hz
  have hpow : h ^ 2 / (z ^ 4) ^ 4 ≤ 4 / z ^ 2 := by
    calc
      _ ≤ (2 * z ^ 7) ^ 2 / (z ^ 4) ^ 4 := by gcongr
      _ = _ := by field_simp; ring
  simp only [div_eq_mul_inv] at hlog hpow ⊢
  linarith

/-- The error in the squared coefficient is quadratic in its increment,
apart from the error in the normalized comparison. -/
private theorem squared_increment_error {z w V P b E : ℝ}
    (hz : 1 ≤ z) (hE : 0 < E) (hzE : 54 * E ≤ z)
    (hV : 0 ≤ V) (hVhi : V / z ^ 4 ≤ 2 * b * z ^ 3)
    (hinc : |w - z ^ 4 - V / z ^ 4| ≤ 27 * E * z ^ 2)
    (hP : |2 * V - P| ≤ E * log (z ^ 4)) :
    |w ^ 2 - (z ^ 4) ^ 2 - P| ≤ ((2 * b + 1) ^ 2 + 58 * E) * z ^ 6 := by
  have hz₀ := zero_lt_one.trans_le hz
  have hw : |w - z ^ 4| ≤ (2 * b + 1) * z ^ 3 := by
    have h := abs_sub_le (w - z ^ 4) (V / z ^ 4) 0
    rw [sub_zero, sub_zero, abs_of_nonneg (div_nonneg hV (by positivity))] at h
    linarith only [h, hinc, hVhi, mul_le_mul_of_nonneg_right hzE (sq_nonneg z),
      mul_nonneg hE.le (sq_nonneg z)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at hsq
  have hp := hP.trans (mul_le_mul_of_nonneg_left (log_fourth_le hz) hE.le)
  have he : w ^ 2 - (z ^ 4) ^ 2 - P =
      (w - z ^ 4) ^ 2 + 2 * z ^ 4 * (w - z ^ 4 - V / z ^ 4) + (2 * V - P) := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) hp).trans
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by positivity : 0 < 2 * z ^ 4)]
  have h₁ : z ≤ z ^ 6 := by simpa using pow_le_pow_right₀ hz (by decide : 1 ≤ 6)
  linarith only [hsq, mul_le_mul_of_nonneg_left hinc (by positivity : 0 ≤ 2 * z ^ 4),
    mul_le_mul_of_nonneg_left h₁ hE.le]

theorem long_numeric {z ν h d a b E A B V P : ℝ} (hz : 2 ≤ z) (hν : 1 ≤ ν)
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E)
    (hzE : 54 * E ≤ z) (hzb : 4 * b ≤ z) (hza : 108 * E / a ≤ z)
    (hd : d ≤ (z ^ 2)⁻¹) (hl : 0 ≤ h) (hu : h ≤ 2 * z ^ 7)
    (hV : a * h ≤ V) (hV' : V ≤ b * h) (hP : |2 * V - P| ≤ E * log (z ^ 4))
    (hA : |A - (1 + V / (z ^ 4) ^ 2)| ≤
      E * (d + h ^ 2 / (z ^ 4) ^ 4 + log (z ^ 4) / (ν * z ^ 4)))
    (hB : |B - (1 + V / (z ^ 4) ^ 2)⁻¹| ≤
      E * (d + h ^ 2 / (z ^ 4) ^ 4 + log (z ^ 4) / (ν * z ^ 4))) :
    z ^ 4 / 2 ≤ z ^ 4 * B⁻¹ ∧ z ^ 4 * B⁻¹ ≤ 2 * z ^ 4 ∧
    2 * (A * B - 1) ≤ 54 * E * (z ^ 2)⁻¹ ∧
    |(z ^ 4 * B⁻¹) ^ 2 - (z ^ 4) ^ 2 - P| ≤ ((2 * b + 1) ^ 2 + 58 * E) * z ^ 6 ∧
    (z ^ 7 / 2 ≤ h →
      a / 4 * z ^ 3 ≤ z ^ 4 * B⁻¹ - z ^ 4 ∧ z ^ 4 * B⁻¹ - z ^ 4 ≤ (2 * b + 1) * z ^ 3) := by
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ := zero_lt_one.trans_le hz₁
  have hV₀ := (mul_nonneg ha.le hl).trans hV
  have hV₂ : V ≤ 2 * b * z ^ 7 := by linarith only [hV', mul_le_mul_of_nonneg_left hu hb.le]
  have ht : V / (z ^ 4) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hV₂, mul_le_mul_of_nonneg_right hzb (pow_nonneg hz₀.le 7)]
  have herror := mul_le_mul_of_nonneg_left (normalized_error_le hz₁ hν hd hl hu) hE.le
  have hε : E * (9 / z ^ 2) ≤ 1 / 6 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hzE, mul_le_mul_of_nonneg_left hz₁ hz₀.le, hz₁]
  obtain ⟨_, hdiff, hd'⟩ := coefficient_defect_of_compared_blocks (by positivity) ht hε
    (hA.trans herror) (hB.trans herror)
  have hq₀ : 1 / 2 ≤ B⁻¹ := by
    linarith only [(abs_le.mp hdiff).1, hε, div_nonneg hV₀ (sq_nonneg (z ^ 4))]
  have hq₁ : B⁻¹ ≤ 2 := by linarith only [(abs_le.mp hdiff).2, hε, ht]
  have hinc : |z ^ 4 * B⁻¹ - z ^ 4 - V / z ^ 4| ≤ 27 * E * z ^ 2 := by
    rw [show z ^ 4 * B⁻¹ - z ^ 4 - V / z ^ 4 =
      z ^ 4 * (B⁻¹ - (1 + V / (z ^ 4) ^ 2)) by field_simp; ring,
      abs_mul, abs_of_pos (pow_pos hz₀ 4)]
    exact (mul_le_mul_of_nonneg_left hdiff (pow_nonneg hz₀.le 4)).trans_eq (by field_simp; norm_num)
  have hVhi : V / z ^ 4 ≤ 2 * b * z ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hV₂]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hq₀ (pow_nonneg hz₀.le 4)],
    by linarith only [mul_le_mul_of_nonneg_left hq₁ (pow_nonneg hz₀.le 4)],
    hd'.trans_eq (by ring),
    squared_increment_error hz₁ hE hzE hV₀ hVhi hinc hP, ?_⟩
  intro hstrong
  have hVlo : a / 2 * z ^ 3 ≤ V / z ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hV, mul_le_mul_of_nonneg_left hstrong ha.le]
  exact ⟨by linarith only [hVlo, (abs_le.mp hinc).1,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hza) (sq_nonneg z)],
    by linarith only [hVhi, (abs_le.mp hinc).2, mul_le_mul_of_nonneg_right hzE (sq_nonneg z),
      mul_nonneg hE.le (sq_nonneg z)]⟩

theorem long_step {u d : ℕ → ℕ → ℝ} {P : ℕ → ℝ} {x : ℕ} {c C a b E H S ν : ℝ}
    (h : LongComparison u d P x c C a b E H S ν) (ha : 0 < a) (hb : 0 < b)
    (hE : 0 < E) (hν : 1 ≤ ν) {k n : ℕ} {z : ℝ}
    (he : u k n = z ^ 4) (hz : 2 ≤ z) (hzE : 54 * E ≤ z)
    (hzb : 4 * b ≤ z) (hza : 108 * E / a ≤ z)
    (hS : S ≤ u k n) (hbounds : ScaleBounds x k n (u k n) (d k n))
    (hlo : c * u k n ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n))
    (hhi : 1 + log ((2 : ℝ) ^ n) ≤ C * u k n ^ 2)
    (j m : ℕ)
    (hl : (u k n) ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j)
    (hh : (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * (u k n) ^ x)
    (h₀ : 0 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n))
    (h₁ : H * log (u k n) ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n))
    (h₂ : log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ 2 * (u k n) ^ (7 / 4 : ℝ)) :
    z ^ 4 / 2 ≤ u j m ∧ u j m ≤ 2 * z ^ 4 ∧
    d j m ≤ 54 * E * (z ^ 2)⁻¹ ∧
    |u j m ^ 2 - (z ^ 4) ^ 2 - (P m - P n)| ≤ ((2 * b + 1) ^ 2 + 58 * E) * z ^ 6 ∧
    (z ^ 7 / 2 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) →
      a / 4 * z ^ 3 ≤ u j m - z ^ 4 ∧ u j m - z ^ 4 ≤ (2 * b + 1) * z ^ 3) := by
  have hz₀ : 0 < z := by linarith
  obtain ⟨hneg, _, hpos⟩ := fourth_powers hz₀
  have hd := hbounds.defect_le
  rw [he, hneg] at hd
  have hds : d k n ≤ 1 / 4 :=
    hd.trans (by rw [← one_div]; gcongr; nlinarith only [pow_le_pow_left₀ (by norm_num) hz 2])
  have hp : 0 ≤ u k n ^ x := by rw [he]; positivity
  obtain ⟨V, A, B, hV, hV', hP, hA, hB, hA', hB'⟩ := h k n j m hS hds hlo hhi
    (by linarith only [hbounds.radius_lower, hp]) (by linarith only [hbounds.radius_upper, hp])
    hl hh h₁ h₂
  rw [he, hpos] at h₂
  rw [he] at hP hA hA' hB'
  rw [hA, hB]
  exact long_numeric hz hν ha hb hE hzE hzb hza hd h₀ h₂ hV hV' hP hA' hB'

theorem choose_long_step {x k n : ℕ} {z H : ℝ} (hz : 2 ≤ z) (hH : 0 < H)
    (hHz : 8 * H ≤ z) (hlo : (z ^ 4) ^ x / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hhi : (2 : ℝ) ^ n / (3 : ℝ) ^ k < 5 / 2 * (z ^ 4) ^ x) :
    ∃ j m : ℕ, k < j ∧ log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) ≤ z ^ 7 ∧
      z ^ 7 / 2 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ z ^ 7 ∧
      H * log (z ^ 4) ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧
      (z ^ 4) ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j ∧ (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * (z ^ 4) ^ x := by
  have hz₁ : 1 ≤ z := by linarith
  have hz₀ := zero_lt_one.trans_le hz₁
  obtain ⟨j, m, hkj, hj, hj', hm, hm', hl, hh⟩ :=
    exists_triadic_dyadic_step k n x (one_le_pow₀ hz₁ (n := 4)) (by positivity : 0 ≤ 3 / 4 * z ^ 7) hlo hhi
  have hz₇ : 128 ≤ z ^ 7 := by linarith only [pow_le_pow_left₀ (by norm_num) hz 7]
  have hj₀ : k < j := by
    obtain he | he := hkj.eq_or_lt
    · subst j
      rw [div_self (by positivity), log_one] at hj
      linarith
    · exact he
  have hl' : z ^ 7 / 2 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) := by
    linarith only [hl, hz₇, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  refine ⟨j, m, hj₀, ?_, hl', ?_, ?_, hm, hm'⟩
  · linarith only [hj', hz₇, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  · linarith only [hh, hz₇, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)]
  · apply le_trans _ hl'
    linarith only [mul_le_mul_of_nonneg_left (log_fourth_le hz₁) hH.le,
      mul_le_mul_of_nonneg_right hHz hz₀.le, pow_le_pow_right₀ hz₁ (by decide : 2 ≤ 7)]

/-- Squared coefficient increments and the growth of the logarithmic radius
are comparable, with constants independent of the admissibility bounds. -/
theorem cycle_numeric {z v w a b F H h g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : 0 < F) (hH : 0 < H) (hz : 2 ≤ z) (hz₁ : 8 * (F + 1) / a ≤ z)
    (hz₂ : F + 5 * H + log (5 / 2) + log 4 ≤ z)
    (hwl : a / 4 * z ^ 3 ≤ w - z ^ 4) (hwh : w - z ^ 4 ≤ (2 * b + 1) * z ^ 3)
    (hd : |v - w| ≤ F * z ^ 2) (hv : v ≤ 5 / 4 * z ^ 4)
    (h₁ : z ^ 7 / 2 ≤ h) (h₂ : h ≤ z ^ 7 + F * z ^ 2) (hg : g ≤ z ^ 7 + F * z ^ 2) :
    a / 8 * z ^ 3 ≤ v - z ^ 4 ∧ z ^ 4 ≤ v ∧ 1 ≤ v ^ 2 - (z ^ 4) ^ 2 ∧
    1 / (12 * (b + 1)) * (v ^ 2 - (z ^ 4) ^ 2) ≤ h ∧
    h ≤ 16 / a * (v ^ 2 - (z ^ 4) ^ 2) ∧
    g + (H * log v + log (5 / 2)) + log 4 ≤ 2 * z ^ 7 := by
  have hz₀ : 0 < z := by linarith
  have hzz : 1 ≤ z := by linarith
  have hlog := log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have hlog' := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hFz : F ≤ z := by linarith
  have hc := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hz₁) (sq_nonneg z)
  have hi : a / 8 * z ^ 3 ≤ v - z ^ 4 := by
    linarith only [hwl, (abs_le.mp hd).1, hc, sq_nonneg z]
  have hi' : v - z ^ 4 ≤ (2 * b + 2) * z ^ 3 := by
    linarith only [hwh, (abs_le.mp hd).2, mul_le_mul_of_nonneg_right hFz (sq_nonneg z)]
  have hv₀ : z ^ 4 ≤ v := by linarith only [hi, show 0 ≤ a / 8 * z ^ 3 by positivity]
  have hsq : a / 8 * z ^ 7 ≤ v ^ 2 - (z ^ 4) ^ 2 := by
    have hl := mul_le_mul_of_nonneg_right hi (pow_nonneg hz₀.le 4)
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hv₀) ((pow_nonneg hz₀.le 4).trans hv₀)]
  have hsq' : v ^ 2 - (z ^ 4) ^ 2 ≤ 6 * (b + 1) * z ^ 7 := by
    have hh : v + z ^ 4 ≤ 3 * z ^ 4 := by linarith only [hv, pow_nonneg hz₀.le 4]
    have hn : 0 ≤ v + z ^ 4 := add_nonneg ((pow_nonneg hz₀.le 4).trans hv₀) (by positivity)
    linarith only [mul_le_mul hi' hh hn (by positivity)]
  have hlogv : log v ≤ 5 * z := by
    have hv' := (pow_pos hz₀ 4).trans_le hv₀
    have he := log_le_log hv' hv
    rw [log_mul (by norm_num) (by positivity)] at he
    linarith only [he, log_fourth_le hzz, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4), hz]
  refine ⟨hi, hv₀, ?_, ?_, ?_, ?_⟩
  · linarith only [hsq, mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hz₁) (pow_nonneg hz₀.le 6),
      mul_nonneg hF.le (pow_nonneg hz₀.le 6), one_le_pow₀ hzz (n := 6)]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hsq', mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ b + 1)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have hz₇ : h ≤ 2 * z ^ 7 := by
      linarith only [h₂, mul_le_mul_of_nonneg_right hFz (sq_nonneg z),
        pow_le_pow_right₀ hzz (by decide : 3 ≤ 7)]
    linarith only [hsq, mul_le_mul_of_nonneg_right hz₇ ha.le]
  · have hh := mul_le_mul_of_nonneg_right hz₂ (sq_nonneg z)
    linarith only [hg, hh, mul_le_mul_of_nonneg_left hlogv hH.le,
      mul_le_mul_of_nonneg_left (show z ≤ z ^ 2 by nlinarith) hH.le,
      le_mul_of_one_le_right hlog (one_le_pow₀ hzz (n := 2)),
      le_mul_of_one_le_right hlog' (one_le_pow₀ hzz (n := 2)),
      pow_le_pow_right₀ hzz (by decide : 3 ≤ 7)]

theorem initial_numeric {u d I D z : ℝ} (hz : 4 ≤ z) (hI : 0 < I) (hD : 4 * I ≤ D)
    {L : ℝ} (hl : z ^ 6 ≤ L) (hh : L < z ^ 6 + log 6)
    (hu : z ^ 4 ≤ u) (hu' : u ≤ z ^ 4 + I * (1 + L) / z ^ 4)
    (hd : d ≤ 2 * ((z ^ 4 + I * (1 + L) / z ^ 4) / z ^ 4 - 1)) :
    |u - z ^ 4| ≤ D * z ^ 3 ∧ d ≤ D * (z ^ 2)⁻¹ ∧
    z ^ 6 ≤ 1 + L ∧ 1 + L ≤ 2 * z ^ 6 := by
  have hz₀ : 0 < z := by linarith
  have h : 1 + L ≤ 2 * z ^ 6 := by
    linarith only [hh, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6),
      pow_le_pow_left₀ (by norm_num) hz 6]
  have he : z ^ 4 + I * (1 + L) / z ^ 4 ≤ z ^ 4 + 2 * I * z ^ 2 := by
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hI.le]
  refine ⟨?_, ?_, by linarith only [hl], h⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    have h' : 2 * I ≤ D * z := by nlinarith only [hI, hD, hz]
    linarith only [hu', he, mul_le_mul_of_nonneg_right h' (sq_nonneg z)]
  · apply hd.trans
    rw [← div_eq_mul_inv]
    have h' := div_le_div_of_nonneg_right he (pow_nonneg hz₀.le 4)
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub h' (le_refl (1 : ℝ))) (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    linarith

end
end SquareIce.FiniteCell.ScaleIteration
