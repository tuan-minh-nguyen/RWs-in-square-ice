import SquareIce.SixVertexBetheNormalization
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
    have hm : Measurable (fun x : ℝ => 1 + (3 / 4) / Real.sinh x ^ 2) := by fun_prop
    apply ((integrable_inv_one_add_sq.const_mul 2).integrableOn).mono'
      ((Real.measurable_log.comp hm).const_mul (1 / 2)).aestronglyMeasurable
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
    have hm : Measurable (fun x : ℝ => 1 + (3 / 4) / Real.sinh x ^ 2) := by fun_prop
    have he : Measurable (fun x : ℝ => Real.exp ((3 / 2) * |x|)) := by fun_prop
    apply ((integrable_exp_neg_abs_half.const_mul 12).integrableOn).mono'
      (he.mul ((Real.measurable_log.comp hm).const_mul (1 / 2))).aestronglyMeasurable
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

end

end SquareIce.SixVertexBethe
