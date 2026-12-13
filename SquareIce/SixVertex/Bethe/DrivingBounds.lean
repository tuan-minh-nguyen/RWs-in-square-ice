import SquareIce.SixVertex.Bethe.CriticalMoment

set_option autoImplicit false
set_option warningAsError true

/-!
# Exponential comparison of the square-ice driving coefficient

We prove the translated driving-coefficient bounds and the elementary
exponential integral used to compare the full-line Bethe density with
`exp(-3*abs(x)/2)`. The driving coefficient is the specialization of
arXiv:2012.11675v2, Appendix A, at square ice.
-/

open MeasureTheory Set Filter

namespace SquareIce.SixVertexBethe

noncomputable section

theorem iceBetheWeight_add_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Real.exp (-(2 * t)) * iceBetheWeight x ≤ iceBetheWeight (x + t) ∧
      iceBetheWeight (x + t) ≤ 3 * Real.exp (-(2 * t)) * iceBetheWeight x := by
  have hplus : Real.exp (2 * (x + t)) = Real.exp (2 * x) * Real.exp (2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hminus : Real.exp (-(2 * (x + t))) = Real.exp (-(2 * x)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hDupper : 1 + 2 * Real.cosh (2 * (x + t)) ≤
      Real.exp (2 * t) * (1 + 2 * Real.cosh (2 * x)) := by
    have he : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by positivity)
    have hne : Real.exp (-(2 * t)) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
    have hprod := mul_le_mul_of_nonneg_left hne (Real.exp_pos (-(2 * x))).le
    rw [Real.cosh_eq, Real.cosh_eq, hplus, hminus]
    nlinarith
  have hDx : 1 + 2 * Real.cosh (2 * x) ≤ 3 * Real.exp (2 * x) := by
    have he := Real.one_le_exp (show 0 ≤ 2 * x by positivity)
    have hne : Real.exp (-(2 * x)) ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.cosh_eq]
    linarith
  have hDxt : Real.exp (2 * x) * Real.exp (2 * t) ≤ 1 + 2 * Real.cosh (2 * (x + t)) := by
    rw [Real.cosh_eq, hplus]
    linarith [Real.exp_pos (-(2 * (x + t)))]
  have hDthree : Real.exp (2 * t) * (1 + 2 * Real.cosh (2 * x)) ≤
      3 * (1 + 2 * Real.cosh (2 * (x + t))) := by
    calc
      _ ≤ Real.exp (2 * t) * (3 * Real.exp (2 * x)) :=
        mul_le_mul_of_nonneg_left hDx (Real.exp_pos _).le
      _ = 3 * (Real.exp (2 * x) * Real.exp (2 * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDxt (by norm_num)
  have hcancel : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hquot : iceBetheWeight x ≤ Real.exp (2 * t) * iceBetheWeight (x + t) := by
    unfold iceBetheWeight
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * (1 + 2 * Real.cosh (2 * x)))).2
    calc
      Real.sqrt 3 = (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * (x + t))))) *
          (Real.pi * (1 + 2 * Real.cosh (2 * (x + t)))) :=
        (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * (x + t))))) *
          (Real.pi * (Real.exp (2 * t) * (1 + 2 * Real.cosh (2 * x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDupper Real.pi_pos.le) (by positivity)
      _ = _ := by ring
  constructor
  · calc
      _ ≤ Real.exp (-(2 * t)) * (Real.exp (2 * t) * iceBetheWeight (x + t)) :=
        mul_le_mul_of_nonneg_left hquot (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, hcancel, one_mul]
  · have hDlower : 1 + 2 * Real.cosh (2 * x) ≤
        (3 * Real.exp (-(2 * t))) * (1 + 2 * Real.cosh (2 * (x + t))) := by
      calc
        _ = Real.exp (-(2 * t)) *
            (Real.exp (2 * t) * (1 + 2 * Real.cosh (2 * x))) := by
          rw [← mul_assoc, hcancel, one_mul]
        _ ≤ Real.exp (-(2 * t)) * (3 * (1 + 2 * Real.cosh (2 * (x + t)))) :=
          mul_le_mul_of_nonneg_left hDthree (Real.exp_pos _).le
        _ = _ := by ring
    unfold iceBetheWeight
    apply (div_le_iff₀
      (by positivity : (0 : ℝ) < Real.pi * (1 + 2 * Real.cosh (2 * (x + t))))).2
    calc
      Real.sqrt 3 = (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * x)))) *
          (Real.pi * (1 + 2 * Real.cosh (2 * x))) :=
        (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ (Real.sqrt 3 / (Real.pi * (1 + 2 * Real.cosh (2 * x)))) *
          (Real.pi * ((3 * Real.exp (-(2 * t))) * (1 + 2 * Real.cosh (2 * (x + t))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDlower Real.pi_pos.le) (by positivity)
      _ = _ := by ring

private theorem exponential_defect_factor_eq (t : ℝ) : Real.exp (-(2 * t)) *
      (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t))) =
      Real.exp ((-(1 / 2)) * t) - Real.exp ((-(7 / 2)) * t) := by
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

theorem integrableOn_iceBethe_exponential_defect :
    IntegrableOn (fun t : ℝ => Real.exp (-(2 * t)) *
      (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).sub
    (integrableOn_exp_mul_Ioi (a := -(7 / 2)) (by norm_num) 0)
  apply h.congr
  exact ae_of_all _ fun t => (exponential_defect_factor_eq t).symm

theorem integral_iceBethe_exponential_defect :
    (∫ t : ℝ in Ioi 0, Real.exp (-(2 * t)) *
      (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))) = 12 / 7 := by
  simp_rw [exponential_defect_factor_eq]
  rw [integral_sub
    (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0)
    (integrableOn_exp_mul_Ioi (a := -(7 / 2)) (by norm_num) 0),
    integral_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0,
    integral_exp_mul_Ioi (a := -(7 / 2)) (by norm_num) 0]
  norm_num

/-- The correction to the critical exponential under convolution. -/
def iceBetheExponentialDefect (x : ℝ) : ℝ :=
  ∫ t in Ioi 0, iceBetheWeight (|x| + t) *
    (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))

private theorem exponential_difference_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)) := by
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  linarith

theorem integrableOn_iceBetheExponentialDefect (x : ℝ) :
    IntegrableOn (fun t : ℝ => iceBetheWeight (|x| + t) *
      (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))) (Ioi 0) := by
  apply (integrableOn_iceBethe_exponential_defect.const_mul (3 * iceBetheWeight |x|)).mono'
    ((continuous_iceBetheWeight.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hd := exponential_difference_nonneg ht.le
  change ‖iceBetheWeight (|x| + t) *
    (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (iceBetheWeight_pos _).le hd)]
  have hupper := (iceBetheWeight_add_bounds (abs_nonneg x) ht.le).2
  calc
    _ ≤ (3 * Real.exp (-(2 * t)) * iceBetheWeight |x|) *
        (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t))) :=
      mul_le_mul_of_nonneg_right hupper hd
    _ = _ := by ring

theorem iceBetheExponentialDefect_bounds (x : ℝ) :
    (12 / 7) * iceBetheWeight x ≤ iceBetheExponentialDefect x ∧
      iceBetheExponentialDefect x ≤ (36 / 7) * iceBetheWeight x := by
  have habs : iceBetheWeight |x| = iceBetheWeight x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, iceBetheWeight_neg]
  have hlower : (∫ t : ℝ in Ioi 0, iceBetheWeight |x| *
      (Real.exp (-(2 * t)) * (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t))))) ≤
      iceBetheExponentialDefect x := by
    apply integral_mono_ae
      (integrableOn_iceBethe_exponential_defect.const_mul (iceBetheWeight |x|))
      (integrableOn_iceBetheExponentialDefect x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hd := exponential_difference_nonneg ht.le
    have h := mul_le_mul_of_nonneg_right
      (iceBetheWeight_add_bounds (abs_nonneg x) ht.le).1 hd
    nlinarith only [h]
  have hupper : iceBetheExponentialDefect x ≤
      ∫ t : ℝ in Ioi 0, (3 * iceBetheWeight |x|) *
        (Real.exp (-(2 * t)) * (Real.exp ((3 / 2) * t) - Real.exp (-((3 / 2) * t)))) := by
    apply integral_mono_ae (integrableOn_iceBetheExponentialDefect x)
      (integrableOn_iceBethe_exponential_defect.const_mul (3 * iceBetheWeight |x|))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hd := exponential_difference_nonneg ht.le
    have h := mul_le_mul_of_nonneg_right
      (iceBetheWeight_add_bounds (abs_nonneg x) ht.le).2 hd
    nlinarith only [h]
  rw [integral_const_mul, integral_iceBethe_exponential_defect, habs] at hlower hupper
  constructor <;> nlinarith only [hlower, hupper]

end

end SquareIce.SixVertexBethe
