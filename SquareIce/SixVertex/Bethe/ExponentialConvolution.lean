import SquareIce.SixVertex.Bethe.DrivingBounds

set_option autoImplicit false
set_option warningAsError true

/-!
# Convolution of the driving coefficient with the critical exponential

Using the critical moment, we identify the correction term for convolution
with `exp(-3*abs(x)/2)`. This is part of the continuum free-energy estimate
for Proposition 3.4; the driving coefficient is from
arXiv:2012.11675v2, Appendix A.
-/

open MeasureTheory Set

namespace SquareIce.SixVertexBethe

noncomputable section

theorem integrable_iceBetheWeight_mul_exp_abs (x : ℝ) :
    Integrable (fun y : ℝ => iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|)) := by
  apply integrable_iceBetheWeight.mul_bdd (by fun_prop)
  apply ae_of_all
  intro y
  change ‖Real.exp (-(3 / 2) * |x - y|)‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))

private theorem integral_Ioi_shift (f : ℝ → ℝ) (x : ℝ) :
    (∫ y in Ioi x, f y) = ∫ t in Ioi 0, f (x + t) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ t : ℝ, ((Ioi x).indicator f) (x + t) :=
      (integral_add_left_eq_self ((Ioi x).indicator f) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change (Ioi x).indicator f (x + t) = (Ioi 0).indicator (fun t => f (x + t)) t
      simp only [Set.indicator_apply, mem_Ioi]
      apply if_congr _ rfl rfl
      constructor <;> intro h <;> linarith

private theorem exponential_difference_indicator (x : ℝ) :
    (fun y : ℝ => iceBetheWeight y * Real.exp (-(3 / 2) * x) * Real.exp ((3 / 2) * y) -
      iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|)) =
      (Ioi x).indicator (fun y => iceBetheWeight y *
        (Real.exp ((3 / 2) * (y - x)) - Real.exp (-(3 / 2) * (y - x)))) := by
  funext y
  have he : Real.exp (-(3 / 2) * x) * Real.exp ((3 / 2) * y) =
      Real.exp ((3 / 2) * (y - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, he]
  simp only [Set.indicator_apply, mem_Ioi]
  by_cases hy : x < y
  · rw [if_pos hy, abs_of_nonpos (sub_nonpos.mpr hy.le), neg_sub]
    ring
  · rw [if_neg hy, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hy))]
    rw [show (3 / 2 : ℝ) * (y - x) = -(3 / 2) * (x - y) by ring]
    ring

private theorem integral_iceBetheWeight_mul_exp_abs_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|)) =
      Real.exp (-(3 / 2) * |x|) - iceBetheExponentialDefect x := by
  have hbase : Integrable (fun y : ℝ =>
      iceBetheWeight y * Real.exp (-(3 / 2) * x) * Real.exp ((3 / 2) * y)) := by
    apply (integrable_iceBetheWeight_mul_exp.const_mul (Real.exp (-(3 / 2) * x))).congr
    exact ae_of_all _ fun y => by ring
  have hbaseInt : (∫ y : ℝ,
      iceBetheWeight y * Real.exp (-(3 / 2) * x) * Real.exp ((3 / 2) * y)) =
      Real.exp (-(3 / 2) * x) := by
    calc
      _ = Real.exp (-(3 / 2) * x) * ∫ y : ℝ, iceBetheWeight y * Real.exp ((3 / 2) * y) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring
      _ = _ := by rw [integral_iceBetheWeight_mul_exp, mul_one]
  have hD : iceBetheExponentialDefect x =
      (∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * x) * Real.exp ((3 / 2) * y)) -
        ∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|) := by
    calc
      _ = ∫ y in Ioi x, iceBetheWeight y *
          (Real.exp ((3 / 2) * (y - x)) - Real.exp (-(3 / 2) * (y - x))) := by
        rw [integral_Ioi_shift]
        simp only [iceBetheExponentialDefect, abs_of_nonneg hx, add_sub_cancel_left, neg_mul]
      _ = ∫ y : ℝ, ((Ioi x).indicator (fun y => iceBetheWeight y *
          (Real.exp ((3 / 2) * (y - x)) - Real.exp (-(3 / 2) * (y - x))))) y :=
        (integral_indicator measurableSet_Ioi).symm
      _ = _ := by
        rw [← exponential_difference_indicator x]
        exact integral_sub hbase (integrable_iceBetheWeight_mul_exp_abs x)
  rw [hbaseInt] at hD
  rw [abs_of_nonneg hx]
  linarith

theorem integral_iceBetheWeight_mul_exp_abs (x : ℝ) :
    (∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|)) =
      Real.exp (-(3 / 2) * |x|) - iceBetheExponentialDefect x := by
  rcases le_total 0 x with hx | hx
  · exact integral_iceBetheWeight_mul_exp_abs_of_nonneg hx
  · have h := integral_iceBetheWeight_mul_exp_abs_of_nonneg (neg_nonneg.mpr hx)
    have heven : (∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |-x - y|)) =
        ∫ y : ℝ, iceBetheWeight y * Real.exp (-(3 / 2) * |x - y|) := by
      rw [← integral_neg_eq_self
        (fun y : ℝ => iceBetheWeight y * Real.exp (-(3 / 2) * |-x - y|)) volume]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      simp only [iceBetheWeight_neg, neg_sub_neg, abs_sub_comm]
    rw [heven] at h
    simpa only [iceBetheExponentialDefect, abs_neg] using h

end

end SquareIce.SixVertexBethe
