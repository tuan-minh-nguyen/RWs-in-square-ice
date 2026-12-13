import SquareIce.SixVertex.Bethe.ExponentialConvolution
import SquareIce.SixVertex.Bethe.Density

set_option autoImplicit false
set_option warningAsError true

/-!
# Exponential bounds for the full-line square-ice Bethe density

We compare the series solution with explicit subsolutions and supersolutions
at exponent `3/2`. The continuum equation is the square-ice specialization
of arXiv:2012.11675v2, (15) and Appendix A. These bounds are used in the
quadratic continuum free-energy estimate for Proposition 3.4.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SquareIce.SixVertexBethe

noncomputable section

private theorem iceBetheExponentialDefect_le_exp (x : ℝ) :
    iceBetheExponentialDefect x ≤ Real.exp (-(3 / 2) * |x|) := by
  have h : 0 ≤ ∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|) :=
    integral_nonneg (fun y => mul_nonneg (iceBetheWeight_pos y).le (Real.exp_pos _).le)
  rw [integral_iceBetheWeight_mul_exp_abs] at h
  linarith

private theorem iceBetheOperator_ofReal_exp {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    iceBetheOperator univ (fun y => ENNReal.ofReal (c * Real.exp (-(3 / 2) * |y|))) x =
      ENNReal.ofReal (c * (Real.exp (-(3 / 2) * |x|) - iceBetheExponentialDefect x)) := by
  have hint : Integrable (fun y : ℝ =>
      iceBetheWeight y * (c * Real.exp (-(3 / 2) * |x - y|))) := by
    apply ((integrable_iceBetheWeight_mul_exp_abs x).const_mul c).congr
    exact ae_of_all _ fun y => by ring
  rw [iceBetheOperator_univ, lconvolution_comm]
  simp only [lconvolution_def, iceBetheDrive]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (iceBetheWeight y * (c * Real.exp (-(3 / 2) * |x - y|))) := by
      apply lintegral_congr
      intro y
      rw [← ENNReal.ofReal_mul (iceBetheWeight_pos y).le]
      congr 1
      rw [sub_eq_add_neg, add_comm x]
    _ = ENNReal.ofReal (∫ y : ℝ,
        iceBetheWeight y * (c * Real.exp (-(3 / 2) * |x - y|))) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y => mul_nonneg (iceBetheWeight_pos y).le
          (mul_nonneg hc (Real.exp_pos _).le))).symm
    _ = _ := by
      apply congrArg ENNReal.ofReal
      calc
        _ = c * ∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|) := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all _ fun y => by ring
        _ = _ := by rw [integral_iceBetheWeight_mul_exp_abs]

private theorem iceBetheOperator_univ_add_const
    (f : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (x : ℝ) :
    iceBetheOperator univ (fun y => f y + c) x =
      iceBetheOperator univ f x + c * (1 / 3) := by
  simp only [iceBetheOperator, Measure.restrict_univ, add_mul]
  rw [lintegral_add_right _ (by fun_prop)]
  rw [lintegral_const_mul (f := fun y : ℝ => iceBetheDrive (x - y)) c (by fun_prop)]
  rw [lintegral_sub_left_eq_self, lintegral_iceBetheDrive]

private theorem le_iceBetheDensity_of_bounded_subsolution
    {f : ℝ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞) (hbound : ∀ x, f x ≤ B)
    (hf : ∀ x, f x ≤ iceBetheDrive x + iceBetheOperator univ f x) (x : ℝ) :
    f x ≤ iceBetheDensity univ x := by
  have hiter (n : ℕ) (y : ℝ) :
      f y ≤ iceBetheDensity univ y + (1 / 3 : ℝ≥0∞) ^ n * B := by
    induction n generalizing y with
    | zero =>
        simpa only [pow_zero, one_mul] using
          (hbound y).trans (le_add_self : B ≤ iceBetheDensity univ y + B)
    | succ n hn =>
        calc
          f y ≤ iceBetheDrive y + iceBetheOperator univ f y := hf y
          _ ≤ iceBetheDrive y + iceBetheOperator univ
              (fun z => iceBetheDensity univ z + (1 / 3 : ℝ≥0∞) ^ n * B) y := by
            gcongr
            exact iceBetheOperator_mono Subset.rfl hn y
          _ = iceBetheDensity univ y + (1 / 3 : ℝ≥0∞) ^ (n + 1) * B := by
            rw [iceBetheOperator_univ_add_const,
              ← add_assoc, ← iceBetheDensity_eq univ y, pow_succ]
            ac_rfl
  have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 3 : ℝ≥0∞) < 1)
  have hrest := ENNReal.Tendsto.mul_const hpow (Or.inr hB)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => iceBetheDensity univ x)
    atTop (𝓝 (iceBetheDensity univ x))).add hrest
  simp only [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n => hiter n x))

theorem iceBetheDensity_univ_exponential_upper (x : ℝ) :
    (iceBetheDensity univ x).toReal ≤ (7 / 12) * Real.exp (-(3 / 2) * |x|) := by
  have hsup (y : ℝ) : iceBetheDrive y + iceBetheOperator univ
      (fun z => ENNReal.ofReal ((7 / 12) * Real.exp (-(3 / 2) * |z|))) y ≤
        ENNReal.ofReal ((7 / 12) * Real.exp (-(3 / 2) * |y|)) := by
    have hdiff := sub_nonneg.mpr (iceBetheExponentialDefect_le_exp y)
    rw [iceBetheDrive, iceBetheOperator_ofReal_exp (by norm_num),
      ← ENNReal.ofReal_add (iceBetheWeight_pos y).le (mul_nonneg (by norm_num) hdiff)]
    apply ENNReal.ofReal_le_ofReal
    have h := (iceBetheExponentialDefect_bounds y).1
    linarith
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (iceBetheDensity_le_of_supersolution hsup x)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

theorem iceBetheDensity_univ_exponential_lower (x : ℝ) :
    (7 / 36) * Real.exp (-(3 / 2) * |x|) ≤ (iceBetheDensity univ x).toReal := by
  let f (y : ℝ) := ENNReal.ofReal ((7 / 36) * Real.exp (-(3 / 2) * |y|))
  have hbound (y : ℝ) : f y ≤ ENNReal.ofReal (7 / 36) := by
    apply ENNReal.ofReal_le_ofReal
    have h : Real.exp (-(3 / 2) * |y|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
    linarith
  have hsub (y : ℝ) : f y ≤ iceBetheDrive y + iceBetheOperator univ f y := by
    have hdiff := sub_nonneg.mpr (iceBetheExponentialDefect_le_exp y)
    dsimp only [f]
    rw [iceBetheDrive, iceBetheOperator_ofReal_exp (by norm_num),
      ← ENNReal.ofReal_add (iceBetheWeight_pos y).le (mul_nonneg (by norm_num) hdiff)]
    apply ENNReal.ofReal_le_ofReal
    have h := (iceBetheExponentialDefect_bounds y).2
    linarith
  have h := ENNReal.toReal_mono (iceBetheDensity_ne_top univ x)
    (le_iceBetheDensity_of_bounded_subsolution ENNReal.ofReal_ne_top hbound hsub x)
  dsimp only [f] at h
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end

end SquareIce.SixVertexBethe
