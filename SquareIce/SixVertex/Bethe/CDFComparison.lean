import SquareIce.SixVertex.Bethe.FiniteRoots
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option warningAsError true

/-!
# Comparison of phase integrals by distribution functions

Using Fubini's theorem and the normalized phase derivative, we compare
phase integrals of finite measures with the same mass. The constant is
exactly `1/3`, the integral of the square-ice driving coefficient.
We use this comparison in the quantitative condensation of finite Bethe
roots, starting from arXiv:2012.11675v2, equations (15), (16), and (19).
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

theorem iceBethePhase_abs_le (x : ℝ) : |iceBethePhase x| ≤ 1 / 6 := by
  have hupper (y : ℝ) := strictMono_iceBethePhase.monotone.ge_of_tendsto
    tendsto_iceBethePhase_atTop y
  apply abs_le.mpr
  constructor
  · have h := hupper (-x)
    rw [iceBethePhase_neg] at h
    linarith
  · exact hupper x

theorem integrable_iceBethePhase_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun y => iceBethePhase (t - y)) μ := by
  apply Integrable.of_bound
    (continuous_iceBethePhase.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (1 / 6)
  exact ae_of_all _ fun y => by
    simpa only [Real.norm_eq_abs, Function.comp_def, Pi.sub_apply, id_eq] using
      iceBethePhase_abs_le (t - y)

private theorem weight_tail (t y : ℝ) :
    (∫ z in Ici y, iceBetheWeight (t - z)) = iceBethePhase (t - y) + 1 / 6 := by
  have hd (z : ℝ) : HasDerivAt (fun z => iceBethePhase (z - t))
      (iceBetheWeight (t - z)) z := by
    have h := (hasDerivAt_iceBethePhase (z - t)).comp z ((hasDerivAt_id z).sub_const t)
    have he : iceBetheWeight (z - t) = iceBetheWeight (t - z) := by
      rw [← neg_sub t z, iceBetheWeight_neg]
    simpa only [Function.comp_def, id_eq, mul_one, he] using h
  have hl : Tendsto (fun z : ℝ => iceBethePhase (z - t)) atTop (𝓝 (1 / 6)) := by
    exact tendsto_iceBethePhase_atTop.comp (by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-t) tendsto_id)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := y) (fun z _ => hd z)
    (fun z _ => (iceBetheWeight_pos (t - z)).le) hl
  rw [integral_Ici_eq_integral_Ioi]
  rw [h, ← neg_sub t y, iceBethePhase_neg]
  ring

private theorem integrable_weight_incidence (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (Function.uncurry (fun z y : ℝ =>
      if y ≤ z then iceBetheWeight (t - z) else 0)) (volume.prod μ) := by
  have hw : Integrable (fun z => iceBetheWeight (t - z)) :=
    (integrable_comp_sub_left iceBetheWeight t).mpr integrable_iceBetheWeight
  convert! (hw.comp_fst μ).indicator (measurableSet_le measurable_snd measurable_fst) using 1

private theorem integrable_weight_cdf (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun z => iceBetheWeight (t - z) * μ.real (Iic z)) := by
  convert! (integrable_weight_incidence μ t).integral_prod_left using 1
  funext z
  change _ = ∫ y, (Iic z).indicator (fun _ => iceBetheWeight (t - z)) y ∂μ
  rw [integral_indicator measurableSet_Iic, integral_const]
  simp [smul_eq_mul, mul_comm]

private theorem phase_integral_eq_cdf (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (∫ y, iceBethePhase (t - y) ∂μ) + μ.real univ / 6 =
      ∫ z, iceBetheWeight (t - z) * μ.real (Iic z) := by
  have hswap := integral_integral_swap (integrable_weight_incidence μ t)
  have hleft : (∫ z, ∫ y, (if y ≤ z then iceBetheWeight (t - z) else 0) ∂μ) =
      ∫ z, iceBetheWeight (t - z) * μ.real (Iic z) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (∫ y, (Iic z).indicator (fun _ => iceBetheWeight (t - z)) y ∂μ) = _
      rw [integral_indicator measurableSet_Iic, integral_const]
      simp [smul_eq_mul, mul_comm]
  have hright : (∫ y, (∫ z, if y ≤ z then iceBetheWeight (t - z) else 0) ∂μ) =
      (∫ y, iceBethePhase (t - y) ∂μ) + μ.real univ / 6 := by
    calc
      _ = ∫ y, iceBethePhase (t - y) + 1 / 6 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change (∫ z, (Ici y).indicator (fun z => iceBetheWeight (t - z)) z) = _
          rw [integral_indicator measurableSet_Ici, weight_tail]
      _ = _ := by
        rw [integral_add (integrable_iceBethePhase_sub μ t) (integrable_const _), integral_const]
        simp [smul_eq_mul, div_eq_mul_inv]
  exact hright.symm.trans (hswap.symm.trans hleft)

theorem iceBethePhase_integral_cdf_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hm : μ.real univ = ν.real univ) {D : ℝ}
    (hD : ∀ z, |μ.real (Iic z) - ν.real (Iic z)| ≤ D) (t : ℝ) :
    |(∫ y, iceBethePhase (t - y) ∂μ) - (∫ y, iceBethePhase (t - y) ∂ν)| ≤ D / 3 := by
  have hiμ := integrable_weight_cdf μ t
  have hiν := integrable_weight_cdf ν t
  have hprod : Integrable (fun z => iceBetheWeight (t - z) *
      (μ.real (Iic z) - ν.real (Iic z))) := by
    convert! hiμ.sub hiν using 1
    ext z
    exact mul_sub _ _ _
  have heq : (∫ y, iceBethePhase (t - y) ∂μ) - (∫ y, iceBethePhase (t - y) ∂ν) =
      ∫ z, iceBetheWeight (t - z) * (μ.real (Iic z) - ν.real (Iic z)) := by
    rw [show (fun z => iceBetheWeight (t - z) *
      (μ.real (Iic z) - ν.real (Iic z))) =
        (fun z => iceBetheWeight (t - z) * μ.real (Iic z) -
          iceBetheWeight (t - z) * ν.real (Iic z)) by ext; ring]
    rw [integral_sub hiμ hiν, ← phase_integral_eq_cdf μ t,
      ← phase_integral_eq_cdf ν t, hm]
    ring
  have hw : Integrable (fun z => iceBetheWeight (t - z)) :=
    (integrable_comp_sub_left iceBetheWeight t).mpr integrable_iceBetheWeight
  rw [heq]
  calc
    _ ≤ ∫ z, |iceBetheWeight (t - z) * (μ.real (Iic z) - ν.real (Iic z))| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, iceBetheWeight (t - z) * D := by
      apply integral_mono hprod.abs (hw.mul_const D)
      intro z
      change |iceBetheWeight (t - z) * (μ.real (Iic z) - ν.real (Iic z))| ≤
        iceBetheWeight (t - z) * D
      rw [abs_mul, abs_of_pos (iceBetheWeight_pos (t - z))]
      exact mul_le_mul_of_nonneg_left (hD z) (iceBetheWeight_pos _).le
    _ = _ := by
      rw [integral_mul_const, integral_sub_left_eq_self, integral_iceBetheWeight]
      ring

end
end SquareIce.SixVertexBethe
