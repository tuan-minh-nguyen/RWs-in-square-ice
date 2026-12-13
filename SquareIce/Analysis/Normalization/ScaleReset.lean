import SquareIce.Analysis.Comparison.CellScaleIteration

/-! # Repeated short comparisons in Proposition 6.6 -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SquareIce.FiniteCell.ScaleIteration

open Real Filter

noncomputable section

/-- We write the reference coefficient as the fourth power of a positive
number. The errors of one short step then have integer exponents. -/
theorem fourth_powers {z : ℝ} (hz : 0 < z) :
    (z ^ 4) ^ (-(1 / 2) : ℝ) = (z ^ 2)⁻¹ ∧
    (z ^ 4) ^ (3 / 2 : ℝ) = z ^ 6 ∧
    (z ^ 4) ^ (7 / 4 : ℝ) = z ^ 7 := by
  rw [rpow_neg (by positivity : 0 ≤ z ^ 4)]
  simp only [← rpow_natCast, ← rpow_mul hz.le]
  norm_num

theorem fourth_root (u : ℝ) (hu : 0 < u) :
    ∃ z > (0 : ℝ), u = z ^ 4 := by
  refine ⟨u ^ (1 / 4 : ℝ), by positivity, ?_⟩
  rw [← rpow_natCast, ← rpow_mul hu.le]
  norm_num

theorem exists_coeff_control (x : ℕ) {B : ℝ} (_hB : 0 ≤ B) :
    ∃ Z ≥ (2 : ℝ), ∀ {z v : ℝ}, Z ≤ z → |v - z ^ 4| ≤ B * z ^ 3 →
      3 / 4 * z ^ 4 ≤ v ∧ v ≤ 5 / 4 * z ^ 4 ∧
      9 / 10 * (z ^ 4) ^ x ≤ v ^ x ∧ v ^ x ≤ 11 / 10 * (z ^ 4) ^ x := by
  have hc : ContinuousAt (fun v : ℝ => v ^ x) 1 := by fun_prop
  obtain ⟨δ, hδ, hpow⟩ := Metric.continuousAt_iff.mp hc (1 / 10) (by norm_num)
  refine ⟨max 2 (max (4 * B) (B / δ + 1)), le_max_left _ _, ?_⟩
  intro z v hz hv
  rw [max_le_iff, max_le_iff] at hz
  have hz₀ : 0 < z := by linarith only [hz.1]
  have hsmall := mul_le_mul_of_nonneg_right hz.2.1 (pow_nonneg hz₀.le 3)
  have ha := abs_le.mp hv
  have hp : dist (v / z ^ 4) 1 < δ := by
    rw [Real.dist_eq, div_sub_one (by positivity), abs_div, abs_of_pos (by positivity : 0 < z ^ 4),
      div_lt_iff₀ (by positivity)]
    have hb : B < z * δ := (div_lt_iff₀ hδ).mp (by linarith only [hz.2.2])
    exact hv.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hb (pow_pos hz₀ 3)])
  have ht := hpow hp
  simp only [Real.dist_eq, one_pow, div_pow, abs_lt] at ht
  have hd : 0 < (z ^ 4) ^ x := by positivity
  exact ⟨by linarith only [ha.1, hsmall], by linarith only [ha.2, hsmall],
    (le_div_iff₀ hd).mp (by linarith only [ht.1]),
    (div_le_iff₀ hd).mp (by linarith only [ht.2])⟩

theorem cutoff_ratio_after_change (x k n : ℕ) {z v : ℝ}
    (hlo : 9 / 10 * (z ^ 4) ^ x ≤ v ^ x) (hhi : v ^ x ≤ 11 / 10 * (z ^ 4) ^ x)
    (hl : 9 / 10 * (z ^ 4) ^ x ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hh : (2 : ℝ) ^ n / (3 : ℝ) ^ k < 11 / 5 * (z ^ 4) ^ x) :
    v ^ x / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k ∧
      (2 : ℝ) ^ n / (3 : ℝ) ^ k < (5 / 2) * v ^ x := by
  have h := pow_nonneg (show 0 ≤ z ^ 4 by positivity) x
  constructor <;> linarith

theorem coeff_rpow_control {z v : ℝ} (hz : 0 < z)
    (hlo : 3 / 4 * z ^ 4 ≤ v) (hhi : v ≤ 5 / 4 * z ^ 4) :
    v ^ (3 / 2 : ℝ) ≤ 2 * z ^ 6 ∧ z ^ 8 ≤ 2 * v ^ 2 ∧
    (z ^ 2)⁻¹ / 4 ≤ v ^ (-(1 / 2) : ℝ) := by
  have hv : 0 < v := lt_of_lt_of_le (by positivity) hlo
  have hp := fourth_powers hz
  have h := rpow_le_rpow hv.le hhi (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [mul_rpow (by norm_num) (by positivity), hp.2.1] at h
  have h5 : (5 / 4 : ℝ) ^ (3 / 2 : ℝ) ≤ 2 := by
    have h' := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rw [rpow_two] at h'
    linarith
  refine ⟨h.trans (mul_le_mul_of_nonneg_right h5 (by positivity)), ?_, ?_⟩
  · nlinarith only [pow_le_pow_left₀ (by positivity) hlo 2, show 0 ≤ z ^ 8 by positivity]
  · rw [rpow_neg hv.le, div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    have h := rpow_le_rpow hv.le hhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [mul_rpow (by norm_num) (by positivity), ← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
      show z ^ 4 = (z ^ 2) ^ 2 by ring, sqrt_sq (sq_nonneg z)] at h
    rw [← sqrt_eq_rpow]
    have h₀ : sqrt (5 / 4 : ℝ) ≤ 4 := by rw [sqrt_le_iff]; norm_num
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg z)])

private theorem log_coefficient_bounds {z v : ℝ} (hz : 2 ≤ z)
    (hlo : 3 / 4 * z ^ 4 ≤ v) (hhi : v ≤ 5 / 4 * z ^ 4) :
    log (5 / 2) ≤ log v ∧ log v ≤ 5 * z ∧ 1 ≤ v := by
  have hz₀ : 1 ≤ z := by linarith
  have hz₁ : 0 < z := by linarith
  have hv : 5 / 2 ≤ v := by linarith only [hlo, pow_le_pow_left₀ (by norm_num) hz 4]
  have h := log_le_log (by linarith : 0 < v) hhi
  rw [log_mul (by norm_num) (by positivity), log_pow] at h
  norm_num at h
  exact ⟨log_le_log (by norm_num) hv, by linarith only [h, log_le_sub_one_of_pos hz₁,
                       log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4), hz₀], by linarith⟩

/-- Local form of the short comparison for the actual coefficient and defect. -/
def ShortComparison (u d : ℕ → ℕ → ℝ) (x M : ℕ) (c C K θ d₀ S : ℝ) : Prop :=
  ∀ k n j m : ℕ, let v := u k n
    S ≤ v → d k n ≤ d₀ →
    c * v ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
    1 + log ((2 : ℝ) ^ n) ≤ C * v ^ 2 →
    v ^ x / 10 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k → (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ 10 * v ^ x →
    v ^ M ≤ (3 : ℝ) ^ j / (3 : ℝ) ^ k → (3 : ℝ) ^ j / (3 : ℝ) ^ k < 3 * v ^ M →
    v ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j → (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * v ^ x →
    d j m ≤ θ * d k n + K * (log v / v) ∧
      |u j m - v| ≤ K * (v * d k n + (log v) ^ 2)

private theorem short_numeric {K θ z v d D : ℝ} (hz : 2 ≤ z)
    (hlo : 3 / 4 * z ^ 4 ≤ v) (hhi : v ≤ 5 / 4 * z ^ 4)
    (hK : 0 < K) (hθ : θ < 1) (hD : 0 ≤ D) (hd : d ≤ (D + 1) * (z ^ 2)⁻¹)
    (hlarge : 64 * K / (1 - θ) ≤ z) :
    K * (log v / v) ≤ (1 - θ) * (z ^ 2)⁻¹ / 8 ∧
    K * (v * d + (log v) ^ 2) ≤ K * (2 * (D + 1) + 25) * z ^ 2 := by
  obtain ⟨_, hlog, hv⟩ := log_coefficient_bounds hz hlo hhi
  have hv₀ := zero_lt_one.trans_le hv
  have hz₀ : 0 < z := by linarith
  constructor
  · have hK' := (div_le_iff₀ (sub_pos.mpr hθ)).mp hlarge
    have h := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 1 - θ)
    rw [← mul_div_assoc, div_le_iff₀ hv₀]
    apply le_trans (mul_le_mul_of_nonneg_left hlog hK.le)
    field_simp
    nlinarith only [h, mul_le_mul_of_nonneg_right hK' (pow_nonneg hz₀.le 3),
      mul_nonneg hK.le (pow_nonneg hz₀.le 3)]
  · have hvd : v * d ≤ 2 * (D + 1) * z ^ 2 := by
      calc
        _ ≤ 2 * z ^ 4 * ((D + 1) * (z ^ 2)⁻¹) :=
          (mul_le_mul_of_nonneg_left hd hv₀.le).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hhi, pow_nonneg hz₀.le 4]) (by positivity))
        _ = _ := by field_simp
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (by linarith only [hvd, pow_le_pow_left₀ (log_nonneg hv) hlog 2]) hK.le

private theorem short_step {x M : ℕ} {u d : ℕ → ℕ → ℝ} {c C K θ d₀ S : ℝ}
    (h : ShortComparison u d x M c C K θ d₀ S) (hM : 1 ≤ M)
    {k n : ℕ} (hv : 1 ≤ u k n) (hlog : log (5 / 2) ≤ log (u k n))
    (hS : S ≤ u k n) (hd : d k n ≤ d₀)
    (hl : c * (u k n) ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n))
    (hh : 1 + log ((2 : ℝ) ^ n) ≤ C * (u k n) ^ 2)
    (hlo : (u k n) ^ x / 2 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k)
    (hhi : (2 : ℝ) ^ n / (3 : ℝ) ^ k < 5 / 2 * (u k n) ^ x) :
    ∃ j m : ℕ, let v := u k n
      k ≤ j ∧ log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) ≤ (M : ℝ) * log v + log 12 ∧
      0 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧
      log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ (M : ℝ) * log v + log 12 ∧
      v ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j ∧ (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * v ^ x ∧
      d j m ≤ θ * d k n + K * (log v / v) ∧
      |u j m - v| ≤ K * (v * d k n + (log v) ^ 2) := by
  let v := u k n
  have hv₀ := zero_lt_one.trans_le hv
  have hlog' := log_nonneg hv
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨j, m, hkj, h3, h3', h2, h2', ha, hb⟩ := exists_triadic_dyadic_step k n x hv
    (mul_nonneg (Nat.cast_nonneg M) hlog') hlo hhi
  have hcmp := h k n j m hS hd hl hh (by linarith only [hlo, pow_nonneg hv₀.le x])
    (by linarith only [hhi, pow_nonneg hv₀.le x]) (by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow]; exact h3)
    (by rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by norm_num)
          (by positivity), log_pow, add_comm]; exact h3') h2 h2'
  exact ⟨j, m, hkj, h3'.le.trans (by gcongr; norm_num),
    (sub_nonneg.mpr (hlog.trans (le_mul_of_one_le_left hlog' hm))).trans ha, hb.le, h2, h2', hcmp⟩

/-- Comparison for the two normalized diagonal entries and the
increment of the transverse energy on long intervals. -/
def LongComparison (u d : ℕ → ℕ → ℝ) (P : ℕ → ℝ) (x : ℕ) (c C a b E H S ν : ℝ) : Prop :=
  ∀ k n j m : ℕ, let v := u k n
    let h := log ((2 : ℝ) ^ m / (2 : ℝ) ^ n)
    S ≤ v → d k n ≤ 1 / 4 →
    c * v ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ n) →
    1 + log ((2 : ℝ) ^ n) ≤ C * v ^ 2 →
    v ^ x / 10 ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k → (2 : ℝ) ^ n / (3 : ℝ) ^ k ≤ 10 * v ^ x →
    v ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j → (2 : ℝ) ^ m / (3 : ℝ) ^ j < 2 * v ^ x →
    H * log v ≤ h → h ≤ 2 * v ^ (7 / 4 : ℝ) →
    ∃ V A B : ℝ, a * h ≤ V ∧ V ≤ b * h ∧ |2 * V - (P m - P n)| ≤ E * log v ∧
      u j m = v * B⁻¹ ∧ d j m = 2 * (A * B - 1) ∧
      |A - (1 + V / v ^ 2)| ≤ E * (d k n + h ^ 2 / v ^ 4 + log v / (ν * v)) ∧
      |B - (1 + V / v ^ 2)⁻¹| ≤ E * (d k n + h ^ 2 / v ^ 4 + log v / (ν * v))

def InitialComparison (u d : ℕ → ℕ → ℝ) (K ν : ℝ) : Prop :=
  ∀ k n, let a := ν + K * (1 + log ((2 : ℝ) ^ n)) / ν
    ν ≤ u k n ∧ u k n ≤ a ∧ 0 ≤ d k n ∧ d k n ≤ 2 * (a / ν - 1)

/-- The estimates on the first `T` short comparisons are uniform in the
input data. The initial and the post-comparison resets use the same argument. -/
theorem exists_short_reset (x M : ℕ) (hM : 1 ≤ M)
    {c C K θ d₀ S D : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hK : 0 < K)
    (hθ : 0 < θ) (hθ' : θ < 1) (hd₀ : 0 < d₀) (hD : 0 ≤ D) :
    ∃ F Z : ℝ, 0 < F ∧ 2 ≤ Z ∧
      ∀ {u d : ℕ → ℕ → ℝ}, ShortComparison u d x M (c / 2) (4 * C) K θ d₀ S →
      (∀ k n, 0 ≤ d k n) →
      ∀ {z : ℝ}, Z ≤ z → ∀ {k n : ℕ},
        c * z ^ 6 ≤ 1 + log ((2 : ℝ) ^ n) → 1 + log ((2 : ℝ) ^ n) ≤ C * z ^ 8 →
        |u k n - z ^ 4| ≤ D * z ^ 3 → d k n ≤ D * (z ^ 2)⁻¹ →
        (z ^ 4) ^ x ≤ (2 : ℝ) ^ n / (3 : ℝ) ^ k →
        (2 : ℝ) ^ n / (3 : ℝ) ^ k < 2 * (z ^ 4) ^ x →
        ∃ j m : ℕ, k ≤ j ∧ log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) ≤ F * z ^ 2 ∧
          0 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ F * z ^ 2 ∧
          |u j m - u k n| ≤ F * z ^ 2 ∧
          3 / 4 * z ^ 4 ≤ u j m ∧ u j m ≤ 5 / 4 * z ^ 4 ∧
          ScaleBounds x j m (u j m) (d j m) := by
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (8 * (D + 1))) hθ'
  have hTD : θ ^ T * D ≤ 1 / 8 := by
    nlinarith only [(lt_div_iff₀ (by positivity : 0 < 8 * (D + 1))).mp hT, pow_nonneg hθ.le T]
  let A := 5 * M + log 12 + K * (2 * (D + 1) + 25)
  have h12 := log_pos (by norm_num : (1 : ℝ) < 12)
  have hA : 0 < A := by dsimp only [A]; positivity
  let F := T * A + 1
  have hF : 0 < F := by dsimp only [F]; positivity
  obtain ⟨Z, hZ, hcontrol⟩ := exists_coeff_control x (by positivity : 0 ≤ D + F)
  refine ⟨F, max Z (max F (max (2 * S) (max ((D + 1) / d₀) (64 * K / (1 - θ))))),
    hF, hZ.trans (le_max_left _ _), ?_⟩
  intro u d h hd z hz k n hl hh hstart hdstart hR hR'
  simp only [max_le_iff] at hz
  have hz₂ := hZ.trans hz.1
  have hz₁ : 1 ≤ z := by linarith only [hz₂]
  have hz₀ := zero_lt_one.trans_le hz₁
  have hz' (l : ℕ) (hl : 1 ≤ l) : z ≤ z ^ l :=
    (pow_one z).symm.le.trans (pow_le_pow_right₀ hz₁ hl)
  have hF' : F * z ^ 2 ≤ C * z ^ 8 := by
    calc
      _ ≤ z * z ^ 2 := by gcongr; exact hz.2.1
      _ = z ^ 3 := by ring
      _ ≤ z ^ 8 := pow_le_pow_right₀ hz₁ (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  have hclose {j m : ℕ} (hb : |u j m - u k n| ≤ F * z ^ 2) :
      |u j m - z ^ 4| ≤ (D + F) * z ^ 3 := by
    have hb' := hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz₁ (by decide : 2 ≤ 3)) hF.le)
    linarith only [hb', hstart, abs_sub_le (u j m) (u k n) (z ^ 4)]
  have hFA {i : ℕ} (hi : i ≤ T) : i * A * z ^ 2 ≤ F * z ^ 2 :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) ≤ T) hA.le).trans
        (by dsimp only [F]; linarith)) (by positivity)
  have hiter (i : ℕ) (hi : i ≤ T) :
      ∃ j m : ℕ, k ≤ j ∧ log ((3 : ℝ) ^ j / (3 : ℝ) ^ k) ≤ i * A * z ^ 2 ∧
        0 ≤ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ∧ log ((2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤ i * A * z ^ 2 ∧
        |u j m - u k n| ≤ i * A * z ^ 2 ∧
        9 / 10 * (z ^ 4) ^ x ≤ (2 : ℝ) ^ m / (3 : ℝ) ^ j ∧
        (2 : ℝ) ^ m / (3 : ℝ) ^ j < 11 / 5 * (z ^ 4) ^ x ∧
        d j m ≤ (θ ^ i * D + 1 / 8) * (z ^ 2)⁻¹ := by
    induction i with
    | zero =>
      refine ⟨k, n, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · simp
      · exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hR
      · exact hR'.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      · exact hdstart.trans (mul_le_mul_of_nonneg_right (by rw [pow_zero]; linarith) (by positivity))
    | succ i ih =>
      obtain ⟨j, m, hkj, hj, hm₀, hm, hdiff, hrl, hrh, hdj⟩ := ih (by omega)
      have hctrl := hcontrol hz.1 (hclose (hdiff.trans (hFA (by omega))))
      obtain ⟨hvl, hvh, hvx, hvx'⟩ := hctrl
      obtain ⟨hv6, hv8, _⟩ := coeff_rpow_control hz₀ hvl hvh
      obtain ⟨hlog₀, hlog, hv⟩ := log_coefficient_bounds hz₂ hvl hvh
      obtain ⟨hcut, hcut'⟩ := cutoff_ratio_after_change x j m hvx hvx' hrl hrh
      have hS : S ≤ u j m := by linarith only [hz.2.2.1, hz' 4 (by decide), hz₀, hvl]
      have hdj' : d j m ≤ (D + 1) * (z ^ 2)⁻¹ := by
        apply hdj.trans
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [mul_le_of_le_one_left hD (pow_le_one₀ hθ.le hθ'.le (n := i))]
      have hd₀' : d j m ≤ d₀ := by
        rw [← div_eq_mul_inv] at hdj'
        apply hdj'.trans
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact (div_le_iff₀ hd₀).mp (hz.2.2.2.1.trans (hz' 2 (by decide)))
      have hl' : c / 2 * (u j m) ^ (3 / 2 : ℝ) ≤ 1 + log ((2 : ℝ) ^ m) := by
        rw [log_div (by positivity) (by positivity)] at hm₀
        linarith only [mul_le_mul_of_nonneg_left hv6 hc.le, hl, hm₀]
      have hh' : 1 + log ((2 : ℝ) ^ m) ≤ 4 * C * (u j m) ^ 2 := by
        rw [log_div (by positivity) (by positivity)] at hm
        linarith only [hm.trans ((hFA (by omega)).trans hF'), hh,
          mul_le_mul_of_nonneg_left hv8 (zero_le_one.trans hC)]
      obtain ⟨j', m', hj', hb, he, he', ha, ha', hdef, hcoeff⟩ :=
        short_step h hM hv hlog₀ hS hd₀' hl' hh' hcut hcut'
      obtain ⟨hθe, hKe⟩ := short_numeric hz₂ hvl hvh hK hθ' hD hdj' hz.2.2.2.2
      have hbound : (M : ℝ) * log (u j m) + log 12 ≤ A * z ^ 2 := by
        have h₁ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M)
        have h₂ := mul_le_mul_of_nonneg_left (hz' 2 (by decide)) (Nat.cast_nonneg M)
        have h₃ := le_mul_of_one_le_right h12.le (one_le_pow₀ hz₁ (n := 2))
        have h₄ : 0 ≤ K * (2 * (D + 1) + 25) * z ^ 2 := by positivity
        dsimp only [A]
        linarith only [h₁, h₂, h₃, h₄]
      have hbound' : K * (2 * (D + 1) + 25) * z ^ 2 ≤ A * z ^ 2 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      have hb' := hb.trans hbound
      have he'' := he'.trans hbound
      rw [log_div (by positivity) (by positivity)] at hj hm hm₀ he hb' he''
      refine ⟨j', m', hkj.trans hj', ?_, ?_, ?_, ?_, hvx.trans ha,
        ha'.trans_le (by linarith only [hvx']), ?_⟩
      · rw [log_div (by positivity) (by positivity), Nat.cast_succ]
        linarith only [hj, hb']
      · rw [log_div (by positivity) (by positivity)]
        linarith only [hm₀, he]
      · rw [log_div (by positivity) (by positivity), Nat.cast_succ]
        linarith only [hm, he'']
      · rw [Nat.cast_succ]
        linarith only [hdiff, hcoeff.trans (hKe.trans hbound'), abs_sub_le (u j' m') (u j m) (u k n)]
      · rw [pow_succ]
        linarith only [hdef, hθe, mul_le_mul_of_nonneg_left hdj hθ.le]
  obtain ⟨j, m, hkj, hj, hm₀, hm, hdiff, hrl, hrh, hdj⟩ := hiter T le_rfl
  have hTb := hFA (le_refl T)
  obtain ⟨hvl, hvh, hvx, hvx'⟩ := hcontrol hz.1 (hclose (hdiff.trans hTb))
  obtain ⟨hcut, hcut'⟩ := cutoff_ratio_after_change x j m hvx hvx' hrl hrh
  refine ⟨j, m, hkj, hj.trans hTb, hm₀, hm.trans hTb, hdiff.trans hTb, hvl, hvh, hd _ _, ?_, hcut, hcut'⟩
  apply hdj.trans
  apply le_trans _ (coeff_rpow_control hz₀ hvl hvh).2.2
  linarith only [mul_le_mul_of_nonneg_right hTD (by positivity : 0 ≤ (z ^ 2)⁻¹)]

end
end SquareIce.FiniteCell.ScaleIteration
