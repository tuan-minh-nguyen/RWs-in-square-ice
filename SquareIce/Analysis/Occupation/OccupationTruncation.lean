import SquareIce.Analysis.Occupation.OccupationGrid
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Truncation and the probability bound in Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set

namespace SquareIce.FiniteCell.ShortInterval.Occupation

noncomputable section

/-- The constant at a fixed time. The three quadratic terms are the current,
the translations and the spatial average. We estimate the clipping error in
the first moment. -/
def fixedCost (m C M K : ℝ) : ℝ :=
  64 * (8 * m * C * K + 128 * m * K * C + m ^ 2 * (C + M)) + 8 * (2 * m * C)

private theorem markov_four_terms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 < x) (I D H Z Y : Ω → ℝ)
    (heq : ∀ᵐ q ∂μ, I q = D q + H q + Z q + Y q)
    (hd : Integrable (fun q => D q ^ 2) μ) (hh : Integrable (fun q => |H q|) μ)
    (hz : Integrable (fun q => Z q ^ 2) μ) (hy : Integrable (fun q => Y q ^ 2) μ) :
    (x / 8) ^ 2 * μ.real {q | |I q| > x / 2} ≤
      (∫ q, D q ^ 2 ∂μ) + x / 8 * (∫ q, |H q| ∂μ) +
        (∫ q, Z q ^ 2 ∂μ) + (∫ q, Y q ^ 2 ∂μ) := by
  let W (q : Ω) := D q ^ 2 + x / 8 * |H q| + Z q ^ 2 + Y q ^ 2
  have h₀ : 0 ≤ᵐ[μ] W := ae_of_all _ fun q => by
    change 0 ≤ W q
    dsimp only [W]
    positivity
  have hi := hh.const_mul (x / 8)
  have h₁ : Integrable W μ := ((hd.add hi).add hz).add hy
  have hmark := mul_meas_ge_le_integral_of_nonneg h₀ h₁ ((x / 8) ^ 2)
  have hsub : μ.real {q | |I q| > x / 2} ≤ μ.real {q | (x / 8) ^ 2 ≤ W q} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [heq] with q hq
    intro h
    change x / 2 < |I q| at h
    change (x / 8) ^ 2 ≤ W q
    dsimp only [W]
    rw [hq] at h
    have hsum := h.trans_le (((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)).trans
      (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _))
    by_contra! hc
    have hH := mul_nonneg (by positivity : 0 ≤ x / 8) (abs_nonneg (H q))
    have hD := sq_nonneg (D q)
    have hZ := sq_nonneg (Z q)
    have hY := sq_nonneg (Y q)
    have hsq (a : ℝ) (ha : a ^ 2 < (x / 8) ^ 2) : |a| < x / 8 :=
      (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact ha)
    have hh' : |H q| < x / 8 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ x / 8 by positivity)
      linarith only [hc, hD, hZ, hY]
    linarith only [hsum, hh', hsq (D q) (by linarith only [hc, hH, hZ, hY]),
      hsq (Z q) (by linarith only [hc, hH, hD, hY]), hsq (Y q) (by linarith only [hc, hH, hD, hZ])]
  refine ((mul_le_mul_of_nonneg_left hsub (sq_nonneg _)).trans hmark).trans_eq ?_
  dsimp only [W]
  have hdi : Integrable (fun q => D q ^ 2 + x / 8 * |H q|) μ := hd.add hi
  have hdiz : Integrable (fun q => D q ^ 2 + x / 8 * |H q| + Z q ^ 2) μ := hdi.add hz
  rw [integral_add hdiz hy, integral_add hdi hz,
    integral_add hd hi, integral_const_mul]

private theorem variance_estimates {m C M K : ℝ} (hm : 0 < m) (hC : 0 < C) (hM : 0 ≤ M)
    (hK : 0 < K)
    {s T γ : ℝ} {r N L t : ℕ} (hs : 1 ≤ s) (hT : 0 < T)
    (hr : (r : ℝ) ^ 2 / T ≤ K * s ^ (-29 : ℝ))
    (hdisp : (4 * (N : ℝ) * t) ^ 2 ≤ K * T * s ^ (-28 : ℝ))
    (hmix : ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ)) (hN : s ^ 24 ≤ (N : ℝ))
    {u : ℝ} (hu : u ∈ Icc 0 (m * T)) :
    8 * u * C * (r : ℝ) ^ 2 * s ^ 14 ≤ 8 * m * C * K * (T ^ 2 * s ^ (-15 : ℝ)) ∧
    2 * u * C * s ^ 8 / s ^ 23 ≤ 2 * m * C * (T * s ^ (-15 : ℝ)) ∧
    128 * u * (4 * (N : ℝ) * t) ^ 2 * C * s ^ 8 ≤
      128 * m * K * C * (T ^ 2 * s ^ (-15 : ℝ)) ∧
    u ^ 2 * (C * s ^ 8 / (N : ℝ) + M * (s ^ 23) ^ 2 * ((L : ℝ) / t) ^ γ) ≤
      m ^ 2 * (C + M) * (T ^ 2 * s ^ (-15 : ℝ)) := by
  have hs₀ := zero_lt_one.trans_le hs
  have hu₀ := hu.1
  have hu₁ := hu.2
  have h1 (a : ℝ) (n : ℕ) (h : a + n ≤ -15) : s ^ a * s ^ n ≤ s ^ (-15 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs₀]
    exact Real.rpow_le_rpow_of_exponent_le hs h
  have h2 (k : ℕ) (h : (8 : ℝ) - k ≤ -15) : s ^ 8 / s ^ k ≤ s ^ (-15 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast s k, ← Real.rpow_sub hs₀]
    exact Real.rpow_le_rpow_of_exponent_le hs (by push_cast; exact h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr' := (div_le_iff₀ hT).mp hr
    calc
      _ ≤ 8 * (m * T) * C * (K * s ^ (-29 : ℝ) * T) * s ^ 14 := by gcongr
      _ = 8 * m * C * K * (T ^ 2 * (s ^ (-29 : ℝ) * s ^ 14)) := by ring
      _ ≤ _ := by gcongr; exact h1 _ _ (by norm_num)
  · rw [mul_div_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu₁ (by norm_num : (0 : ℝ) ≤ 2)) hC.le)
      (h2 23 (by norm_num)) (by positivity) (by positivity)).trans_eq (by ring)
  · calc
      _ ≤ 128 * (m * T) * (K * T * s ^ (-28 : ℝ)) * C * s ^ 8 := by gcongr
      _ = 128 * m * K * C * (T ^ 2 * (s ^ (-28 : ℝ) * s ^ 8)) := by ring
      _ ≤ _ := by gcongr; exact h1 _ _ (by norm_num)
  · have hN' : 0 < (N : ℝ) := (by positivity : 0 < s ^ 24).trans_le hN
    have ha : C * s ^ 8 / (N : ℝ) ≤ C * s ^ (-15 : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (by positivity)
        (by positivity) hN).trans (h2 24 (by norm_num))) hC.le
    have hb : M * (s ^ 23) ^ 2 * ((L : ℝ) / t) ^ γ ≤ M * s ^ (-15 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hmix (by positivity : 0 ≤ M * (s ^ 23) ^ 2)).trans ?_
      rw [mul_assoc, ← pow_mul, mul_comm (s ^ (23 * 2 : ℕ))]
      exact mul_le_mul_of_nonneg_left (h1 _ _ (by norm_num)) hM
    exact (mul_le_mul (pow_le_pow_left₀ hu₀ hu₁ 2) (add_le_add ha hb)
      (by positivity) (sq_nonneg _)).trans_eq (by ring)

/-- We apply Markov's inequality to the clipping error and the quadratic
bounds to the two currents and the translated average. -/
theorem occupation_fixed_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m C M K δ : ℝ} (hm : 0 < m) (hC : 0 < C) (hM : 0 ≤ M)
    (hK : 0 < K) (hδ : δ < 1 / 8)
    {s T γ : ℝ} {r N L t : ℕ} (hs : 1 ≤ s) (hT : 0 < T)
    (hr : (r : ℝ) ^ 2 / T ≤ K * s ^ (-29 : ℝ))
    (hdisp : (4 * (N : ℝ) * t) ^ 2 ≤ K * T * s ^ (-28 : ℝ))
    (hmix : ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ)) (hN : s ^ 24 ≤ (N : ℝ))
    {u : ℝ} (hu : u ∈ Icc 0 (m * T)) (I D H Z Y : Ω → ℝ)
    (heq : ∀ᵐ q ∂μ, I q = D q + H q + Z q + Y q)
    (hb : Integrable (fun q => D q ^ 2) μ ∧ Integrable (fun q => |H q|) μ ∧
        Integrable (fun q => Z q ^ 2) μ ∧ Integrable (fun q => Y q ^ 2) μ ∧
        (∫ q, D q ^ 2 ∂μ) ≤ 8 * u * C * (r : ℝ) ^ 2 * s ^ 14 ∧
        (∫ q, |H q| ∂μ) ≤ 2 * u * C * s ^ 8 / s ^ 23 ∧
        (∫ q, Z q ^ 2 ∂μ) ≤ 128 * u * (4 * (N : ℝ) * t) ^ 2 * C * s ^ 8 ∧
        (∫ q, Y q ^ 2 ∂μ) ≤ u ^ 2 * (C * s ^ 8 / (N : ℝ) +
          M * (s ^ 23) ^ 2 * ((L : ℝ) / t) ^ γ)) :
    μ.real {q | |I q| > T * s ^ (-δ) / 2} ≤ fixedCost m C M K * s ^ (-14 : ℝ) := by
  obtain ⟨hd, hh, hz, hy, hD, hH, hZ, hY⟩ := hb
  have hs₀ := zero_lt_one.trans_le hs
  let x := T * s ^ (-δ)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hmark := markov_four_terms μ hx I D H Z Y heq hd hh hz hy
  obtain ⟨hd', hh', hz', hy'⟩ := variance_estimates hm hC hM hK hs hT hr hdisp hmix hN hu
  have hlin : T * s ^ (-15 : ℝ) ≤ x * s ^ (-14 : ℝ) := by
    dsimp only [x]
    rw [mul_assoc, ← Real.rpow_add hs₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hδ])) hT.le
  have hquad : T ^ 2 * s ^ (-15 : ℝ) ≤ x ^ 2 * s ^ (-14 : ℝ) := by
    dsimp only [x]
    rw [mul_pow, mul_assoc, ← Real.rpow_two (s ^ (-δ)), ← Real.rpow_mul hs₀.le,
      ← Real.rpow_add hs₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [hδ])) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < (x / 8) ^ 2 by positivity)
  refine hmark.trans ((add_le_add (add_le_add (add_le_add
    (hD.trans (hd'.trans (mul_le_mul_of_nonneg_left hquad (by positivity))))
    (mul_le_mul_of_nonneg_left
      (hH.trans (hh'.trans (mul_le_mul_of_nonneg_left hlin (by positivity)))) (by positivity)))
    (hZ.trans (hz'.trans (mul_le_mul_of_nonneg_left hquad (by positivity)))))
    (hY.trans (hy'.trans (mul_le_mul_of_nonneg_left hquad (by positivity))))).trans_eq ?_)
  dsimp only [fixedCost]
  ring

/-- We apply the grid estimate to nondecreasing occupation integrals. -/
theorem occupation_uniform_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m C M K δ : ℝ} (hm : 0 < m) (hC : 0 < C) (hM : 0 ≤ M)
    (hK : 0 < K) (hδ : δ < 1 / 8)
    {s T γ : ℝ} {r N L t : ℕ} (hs : 1 ≤ s) (hT : 0 < T)
    (hr : (r : ℝ) ^ 2 / T ≤ K * s ^ (-29 : ℝ))
    (hdisp : (4 * (N : ℝ) * t) ^ 2 ≤ K * T * s ^ (-28 : ℝ))
    (hmix : ((L : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ)) (hN : s ^ 24 ≤ (N : ℝ))
    {E : ℝ} {J : ℕ} (hE : 0 ≤ E) (hJ : 0 < J) (hJ' : (J : ℝ) ≤ 2 * s ^ 2)
    (hmesh : 2 * m * T * E ≤ J * (T * s ^ (-δ))) (I : ℝ → Ω → ℝ)
    (hmono : ∀ q, MonotoneOn (fun u => I u q) (Icc 0 (m * T)))
    (hb : ∀ u ∈ Icc 0 (m * T), ∃ D H Z Y : Ω → ℝ,
        (∀ᵐ q ∂μ, I u q - u * E = D q + H q + Z q + Y q) ∧
        Integrable (fun q => D q ^ 2) μ ∧ Integrable (fun q => |H q|) μ ∧
        Integrable (fun q => Z q ^ 2) μ ∧ Integrable (fun q => Y q ^ 2) μ ∧
        (∫ q, D q ^ 2 ∂μ) ≤ 8 * u * C * (r : ℝ) ^ 2 * s ^ 14 ∧
        (∫ q, |H q| ∂μ) ≤ 2 * u * C * s ^ 8 / s ^ 23 ∧
        (∫ q, Z q ^ 2 ∂μ) ≤ 128 * u * (4 * (N : ℝ) * t) ^ 2 * C * s ^ 8 ∧
        (∫ q, Y q ^ 2 ∂μ) ≤ u ^ 2 * (C * s ^ 8 / (N : ℝ) +
          M * (s ^ 23) ^ 2 * ((L : ℝ) / t) ^ γ)) :
    μ.real {q | ∃ v ∈ Icc 0 m, |I (T * v) q - T * v * E| > T * s ^ (-δ)} ≤
      3 * fixedCost m C M K * s ^ (-12 : ℝ) := by
  have hpos : 0 ≤ fixedCost m C M K := by dsimp only [fixedCost]; positivity
  refine le_trans (occupation_grid_le μ I hE (by positivity) hT hm hJ hmesh hmono ?_)
    (occupation_grid_cost hs hpos hJ')
  intro u hu
  obtain ⟨D, H, Z, Y, heq, h⟩ := hb u hu
  exact occupation_fixed_le μ hm hC hM hK hδ hs hT hr hdisp hmix hN hu
    (fun q => I u q - u * E) D H Z Y heq h

/-- We clip a real local function to the interval $[-K,K]$. -/
def clip (K x : ℝ) : ℝ := max (-K) (min x K)

theorem abs_clip_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_sq_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : clip K x ^ 2 ≤ x ^ 2 := by
  rcases le_total x K with hx | hx
  · rw [clip, min_eq_left hx]
    rcases le_total (-K) x with hl | hl
    · rw [max_eq_right hl]
    rw [max_eq_left hl]
    nlinarith only [hK, hl]
  rw [clip, min_eq_right hx, max_eq_right (by linarith)]
  nlinarith

theorem abs_sub_clip_le {K : ℝ} (hK : 0 < K) (x : ℝ) : |x - clip K x| ≤ x ^ 2 / K := by
  rcases le_total x K with hx | hx
  · rw [clip, min_eq_left hx]
    rcases le_total (-K) x with hl | hl
    · rw [max_eq_right hl, sub_self, abs_zero]
      positivity
    rw [max_eq_left hl, abs_of_nonpos (by linarith), le_div_iff₀ hK]
    nlinarith [sq_nonneg (x + K)]
  rw [clip, min_eq_right hx, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hK]
  nlinarith [sq_nonneg (x - K)]

theorem measurable_clip {Ω : Type*} [MeasurableSpace Ω] {b : Ω → ℝ} (K : ℝ) (hb : Measurable b) :
    Measurable (fun q => clip K (b q)) :=
  measurable_const.max (hb.min measurable_const)

theorem integral_abs_sub_clip_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Ω → ℝ} (hb : Measurable b) (hi : Integrable (fun q => b q ^ 2) μ)
    {K : ℝ} (hK : 0 < K) :
    (∫ q, |b q - clip K (b q)| ∂μ) ≤ (∫ q, b q ^ 2 ∂μ) / K := by
  have h := hi.div_const K
  have hi' : Integrable (fun q => |b q - clip K (b q)|) μ :=
    h.mono' (hb.sub (measurable_clip K hb)).norm.aestronglyMeasurable
      (ae_of_all _ fun q => by simpa only [Real.norm_eq_abs, abs_abs] using abs_sub_clip_le hK (b q))
  exact (integral_mono hi' h (fun q => abs_sub_clip_le hK (b q))).trans_eq (integral_div _ _)

theorem integral_clip_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Ω → ℝ} (hb : Measurable b) (hi : Integrable (fun q => b q ^ 2) μ)
    {K : ℝ} (hK : 0 ≤ K) :
    (∫ q, clip K (b q) ^ 2 ∂μ) ≤ ∫ q, b q ^ 2 ∂μ := by
  have hi' : Integrable (fun q => clip K (b q) ^ 2) μ :=
    hi.mono' ((measurable_clip K hb).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact clip_sq_le hK (b q))
  exact integral_mono hi' hi (fun q => clip_sq_le hK (b q))


end
end SquareIce.FiniteCell.ShortInterval.Occupation
