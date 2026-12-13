import SquareIce.SixVertex.Bethe.Normalization
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic

set_option autoImplicit false
set_option warningAsError true

/-!
# Integrability of the square-ice free-energy integrand

At `a = b = c = 1`, the real logarithmic factor in
arXiv:2012.11675v2, (14), (22) and (58), agrees away from zero with
`(1/2) * log (1 + (3/4) / sinh(x)^2)`. We prove integrability of
this literal Lebesgue-integral representative, including across zero,
and integrability after multiplication by the continuum Bethe density.
-/

open MeasureTheory Set Filter
open scoped Interval Topology

namespace SquareIce.SixVertexBethe

noncomputable section

def iceBetheLogWeight (x : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)

def iceBetheLogDerivative (x : ℝ) : ℝ :=
  3 * Real.cosh x / (Real.sinh x * (4 * Real.sinh x ^ 2 + 3))

theorem iceBetheLogWeight_nonneg (x : ℝ) : 0 ≤ iceBetheLogWeight x := by
  unfold iceBetheLogWeight
  exact mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem iceBetheLogWeight_neg (x : ℝ) : iceBetheLogWeight (-x) = iceBetheLogWeight x := by
  simp [iceBetheLogWeight, Real.sinh_neg]

theorem iceBetheLogWeight_abs (x : ℝ) : iceBetheLogWeight |x| = iceBetheLogWeight x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx,iceBetheLogWeight_neg]

theorem iceBetheLogWeight_zero : iceBetheLogWeight 0 = 0 := by simp [iceBetheLogWeight]

@[fun_prop]
theorem measurable_iceBetheLogWeight : Measurable iceBetheLogWeight := by
  unfold iceBetheLogWeight
  fun_prop

theorem intervalIntegrable_iceBethe_logWeight (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ =>
      (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)) volume a b := by
  have hm : MeromorphicOn (fun x : ℝ => 1 + (3 / 4) / Real.sinh x ^ 2) [[a, b]] :=
    (MeromorphicOn.const 1).add ((MeromorphicOn.const (3 / 4)).div
      (Real.analyticOnNhd_sinh.meromorphicOn.pow 2))
  exact hm.intervalIntegrable_log.const_mul (1 / 2)

private theorem abs_iceBethe_logWeight_le {x : ℝ} (hx : 1 ≤ |x|) :
    |(1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)| ≤
      2 * (1 + x ^ 2)⁻¹ := by
  have hxsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  have habs : |x| ≤ |Real.sinh x| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg x)
  have hsq : x ^ 2 ≤ Real.sinh x ^ 2 := by
    nlinarith [sq_abs x, sq_abs (Real.sinh x), abs_nonneg x, abs_nonneg (Real.sinh x)]
  have hs : 0 < Real.sinh x ^ 2 := by linarith
  have hlog : 0 ≤ Real.log (1 + (3 / 4) / Real.sinh x ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog)]
  calc
    _ ≤ Real.log (1 + (3 / 4) / Real.sinh x ^ 2) :=
      mul_le_of_le_one_left hlog (by norm_num)
    _ ≤ (3 / 4) / Real.sinh x ^ 2 := by
      have h := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < 1 + (3 / 4) / Real.sinh x ^ 2)
      linarith
    _ ≤ 2 / (1 + x ^ 2) := (div_le_div_iff₀ hs (by positivity)).2 (by nlinarith)
    _ = _ := div_eq_mul_inv _ _

theorem integrable_iceBethe_logWeight :
    Integrable (fun x : ℝ => (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)) := by
  have hin : IntegrableOn (fun x : ℝ =>
      (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)) (Icc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
      (intervalIntegrable_iceBethe_logWeight (-1) 1)
  have hout : IntegrableOn (fun x : ℝ =>
      (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)) (Icc (-1) 1)ᶜ := by
    apply ((integrable_inv_one_add_sq.const_mul 2).integrableOn).mono'
      measurable_iceBetheLogWeight.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    change |(1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)| ≤ 2 * (1 + x ^ 2)⁻¹
    exact abs_iceBethe_logWeight_le (le_of_lt (lt_of_not_ge fun h => hx (abs_le.mp h)))
  have h := hin.union hout
  rwa [union_compl_self, integrableOn_univ] at h

/-- The continuum free-energy integral is absolutely convergent. -/
theorem integrable_iceBetheDensity_mul_logWeight (s : Set ℝ) :
    Integrable (fun x : ℝ => (iceBetheDensity s x).toReal *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) := by
  apply integrable_iceBethe_logWeight.bdd_mul
    (measurable_iceBetheDensity s).ennreal_toReal.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (iceBetheDensity_le s x)
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h

private theorem abs_weighted_iceBethe_logWeight_le {x : ℝ} (hx : 1 ≤ |x|) :
    |Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))| ≤
        12 * Real.exp (-|x| / 2) := by
  have hsq : Real.sinh |x| ^ 2 = Real.sinh x ^ 2 := by
    rw [← Real.abs_sinh, sq_abs]
  have hsin : Real.exp |x| / 4 ≤ Real.sinh |x| := by
    rw [Real.sinh_eq]
    have h₁ := Real.add_one_le_exp |x|
    have h₂ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
    linarith
  have hsinpos : 0 < Real.sinh x ^ 2 := by
    rw [← hsq]
    positivity
  have hlog : 0 ≤ Real.log (1 + (3 / 4) / Real.sinh x ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hbound : |(1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)| ≤
      12 * Real.exp (-(2 * |x|)) := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog)]
    calc
      _ ≤ Real.log (1 + (3 / 4) / Real.sinh x ^ 2) :=
        mul_le_of_le_one_left hlog (by norm_num)
      _ ≤ (3 / 4) / Real.sinh x ^ 2 := by
        have h := Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + (3 / 4) / Real.sinh x ^ 2)
        linarith
      _ ≤ 12 / Real.exp |x| ^ 2 :=
        (div_le_div_iff₀ hsinpos (by positivity)).2 (by
          rw [← hsq]
          nlinarith [Real.exp_pos |x|, Real.sinh_nonneg_iff.mpr (abs_nonneg x)])
      _ = _ := by
        rw [Real.exp_neg, show 2 * |x| = |x| + |x| by ring, Real.exp_add,
          pow_two, div_eq_mul_inv]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp ((3 / 2) * |x|) * (12 * Real.exp (-(2 * |x|))) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = 12 * Real.exp ((3 / 2) * |x| + -(2 * |x|)) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

private theorem integrable_exp_neg_abs_half :
    Integrable (fun x : ℝ => Real.exp (-|x| / 2)) := by
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-|x| / 2)) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [abs_of_pos hx]
    congr 1
    ring
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-|x| / 2)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hneg.union hpos)

/-- The logarithmic factor is integrable with the critical exponential weight. -/
theorem integrable_exp_mul_iceBethe_logWeight :
    Integrable (fun x : ℝ => Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) := by
  have hin : IntegrableOn (fun x : ℝ => Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) (Icc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
      ((intervalIntegrable_iceBethe_logWeight (-1) 1).continuousOn_mul (by fun_prop))
  have hout : IntegrableOn (fun x : ℝ => Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) (Icc (-1) 1)ᶜ := by
    have he : Measurable (fun x : ℝ => Real.exp ((3 / 2) * |x|)) := by fun_prop
    apply ((integrable_exp_neg_abs_half.const_mul 12).integrableOn).mono'
      (he.mul measurable_iceBetheLogWeight).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    change |Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))| ≤ 12 * Real.exp (-|x| / 2)
    exact abs_weighted_iceBethe_logWeight_le
      (le_of_lt (lt_of_not_ge fun h => hx (abs_le.mp h)))
  have h := hin.union hout
  rwa [union_compl_self, integrableOn_univ] at h

theorem iceBethe_logWeight_le_exp {x : ℝ} (hx : 1 ≤ |x|) :
    (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2) ≤
      12 * Real.exp (-(3 / 2) * |x|) := by
  have h := (le_abs_self _).trans (abs_weighted_iceBethe_logWeight_le hx)
  have he : Real.exp (-|x| / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  have hb : Real.exp ((3 / 2) * |x|) *
      ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2)) ≤ 12 := by linarith
  have hcancel : Real.exp (-(3 / 2) * |x|) * Real.exp ((3 / 2) * |x|) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = Real.exp (-(3 / 2) * |x|) * (Real.exp ((3 / 2) * |x|) *
        ((1 / 2) * Real.log (1 + (3 / 4) / Real.sinh x ^ 2))) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-(3 / 2) * |x|) * 12 := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by ring

theorem iceBetheLogDerivative_pos {x : ℝ} (hx : 0 < x) : 0 < iceBetheLogDerivative x := by
  unfold iceBetheLogDerivative
  exact div_pos (mul_pos (by norm_num) (Real.cosh_pos x))
    (mul_pos (Real.sinh_pos_iff.mpr hx) (by positivity))

theorem hasDerivAt_iceBetheLogWeight {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt iceBetheLogWeight (-iceBetheLogDerivative x) x := by
  have hs : Real.sinh x ≠ 0 := by simpa only [ne_eq,Real.sinh_eq_zero] using hx
  have harg : (0 : ℝ) < 1 + (3 / 4) / Real.sinh x ^ 2 := by positivity
  have h := (((hasDerivAt_const x (3 / 4 : ℝ)).div
    ((Real.hasDerivAt_sinh x).pow 2) (pow_ne_zero _ hs)).const_add 1).log harg.ne'
  have hm := h.const_mul (1 / 2 : ℝ)
  convert! hm using 1
  simp only [Pi.pow_apply,Pi.div_apply]
  unfold iceBetheLogDerivative
  field_simp
  ring

theorem tendsto_iceBetheLogWeight_atTop : Tendsto iceBetheLogWeight atTop (𝓝 0) := by
  have harg : Tendsto (fun x : ℝ => -(3 / 2) * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have he := (Real.tendsto_exp_atBot.comp harg).const_mul 12
  have he' : Tendsto (fun x : ℝ => 12 * Real.exp (-(3 / 2) * x)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using he
  apply squeeze_zero' (Eventually.of_forall iceBetheLogWeight_nonneg) _ he'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h := iceBethe_logWeight_le_exp (show 1 ≤ |x| by linarith [le_abs_self x])
  simpa only [abs_of_nonneg (zero_le_one.trans hx),iceBetheLogWeight] using h

theorem integrableOn_iceBetheLogDerivative {a : ℝ} (ha : 0 < a) :
    IntegrableOn iceBetheLogDerivative (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := fun x => -iceBetheLogWeight x) (l := (0 : ℝ))
    (fun x hx => by
      convert! (hasDerivAt_iceBetheLogWeight (ha.trans_le hx).ne').neg using 1
      simp)
    (fun x hx => (iceBetheLogDerivative_pos (ha.trans hx)).le)
    (by simpa only [neg_zero] using tendsto_iceBetheLogWeight_atTop.neg)

theorem integral_iceBetheLogDerivative {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi a, iceBetheLogDerivative x) = iceBetheLogWeight a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x => -iceBetheLogWeight x) (l := (0 : ℝ)) (a := a)
    (fun x hx => by
      convert! (hasDerivAt_iceBetheLogWeight (ha.trans_le hx).ne').neg using 1
      simp)
    (fun x hx => (iceBetheLogDerivative_pos (ha.trans hx)).le)
    (by simpa only [neg_zero] using tendsto_iceBetheLogWeight_atTop.neg)
  simpa only [zero_sub,neg_neg] using h

def iceBetheCappedLogWeight (a x : ℝ) : ℝ := iceBetheLogWeight (max a |x|)

theorem strictAntiOn_iceBetheLogWeight : StrictAntiOn iceBetheLogWeight (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun x hx => (hasDerivAt_iceBetheLogWeight (ne_of_gt hx)).continuousAt.continuousWithinAt)
  intro x hx
  have hx0 : 0 < x := by simpa only [interior_Ioi,mem_Ioi] using hx
  rw [(hasDerivAt_iceBetheLogWeight hx0.ne').deriv]
  exact neg_neg_of_pos (iceBetheLogDerivative_pos hx0)

theorem iceBetheCappedLogWeight_nonneg (a x : ℝ) : 0 ≤ iceBetheCappedLogWeight a x :=
  iceBetheLogWeight_nonneg _

theorem iceBetheCappedLogWeight_eq {a x : ℝ} (hx : a ≤ |x|) :
    iceBetheCappedLogWeight a x = iceBetheLogWeight x := by
  rw [iceBetheCappedLogWeight,max_eq_right hx,iceBetheLogWeight_abs]

theorem iceBetheCappedLogWeight_le {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    iceBetheCappedLogWeight a x ≤ iceBetheLogWeight x := by
  rw [iceBetheCappedLogWeight,← iceBetheLogWeight_abs x]
  exact strictAntiOn_iceBetheLogWeight.antitoneOn (abs_pos.mpr hx)
    (lt_of_lt_of_le ha (le_max_left _ _)) (le_max_right _ _)

theorem iceBetheLogWeight_le_log_inv {x : ℝ} (hx : x ≠ 0) :
    iceBetheLogWeight x ≤ Real.log (1 + 1 / |x|) := by
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hsin : |x| ≤ |Real.sinh x| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg x)
  have hs : 0 < Real.sinh x ^ 2 := by
    have hs0 : Real.sinh x ≠ 0 := by simpa only [ne_eq,Real.sinh_eq_zero] using hx
    exact sq_pos_of_ne_zero hs0
  have hsq : |x| ^ 2 ≤ Real.sinh x ^ 2 := by
    nlinarith [sq_abs (Real.sinh x),abs_nonneg (Real.sinh x)]
  have hratio : (3 / 4) / Real.sinh x ^ 2 ≤ 1 / |x| ^ 2 :=
    (div_le_div_iff₀ hs (by positivity)).mpr (by nlinarith [sq_nonneg |x|])
  have hinv : 0 ≤ 1 / |x| := by positivity
  have harg : 1 + (3 / 4) / Real.sinh x ^ 2 ≤ (1 + 1 / |x|) ^ 2 := by
    have heq : (1 / |x|) ^ 2 = 1 / |x| ^ 2 := by rw [div_pow,one_pow]
    nlinarith [hratio]
  calc
    _ ≤ (1 / 2) * Real.log ((1 + 1 / |x|) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

theorem iceBetheLogWeight_cutoff_le {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    iceBetheLogWeight (1 / (2 * ((N : ℝ) + n))) ≤ Real.log (6 * (N : ℝ)) := by
  let a : ℝ := 1 / (2 * ((N : ℝ) + n))
  have ha : 0 < a := by dsimp [a]; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hrel : (2 : ℝ) * n ≤ N := by exact_mod_cast hnN
  calc
    _ ≤ Real.log (1 + 1 / |a|) := iceBetheLogWeight_le_log_inv ha.ne'
    _ ≤ _ := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_pos ha]
      dsimp [a]
      rw [one_div_one_div]
      linarith


end

end SquareIce.SixVertexBethe
