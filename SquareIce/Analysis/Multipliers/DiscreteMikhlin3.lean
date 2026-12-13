import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SquareIce.Analysis.Multipliers.DiscreteMikhlin2

/-!
# Joint third-coordinate decay and the smooth 2D Mikhlin kernel

This file completes the regular periodic kernel calculation begun in
`DiscreteMikhlin2`: third derivatives transfer in either coordinate, the joint
third derivatives give cubic decay in each coordinate, and the full kernel on
`(Fin 2 → ℤ)` is absolutely summable.  The two coordinate-zero fibers are
handled by the one-coordinate estimates, not by an artificial decay claim.
A finite convolution with this kernel is uniformly bounded by the product of
the kernel's `ℓ¹` norm and the input's finite `ℓ¹` norm.

Mathematical reference: Amri--Kerfaf, arXiv:1901.02924v1, Theorems 2.7--2.8
(the regular `C^{d+1}` part only).  No singular Calderón--Zygmund or general
`ℓ^p` multiplier theorem is asserted.  The Lean code is original.
-/

open scoped BigOperators Topology Real ComplexConjugate
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- Third partial derivatives in the outer (`Fin 2` index `0`) coordinate
transfer exactly to the two-dimensional Fourier kernel. -/
theorem periodicKernel2_eq_third_outer
    {m m₁ m₂ m₃ : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hm₃joint : Continuous (Function.uncurry m₃))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hp₁ : ∀ y, Function.Periodic (fun x => m₁ x y) 1)
    (hp₂ : ∀ y, Function.Periodic (fun x => m₂ x y) 1)
    (hder : ∀ x y, HasDerivAt (fun x => m x y) (m₁ x y) x)
    (hder₁ : ∀ x y, HasDerivAt (fun x => m₁ x y) (m₂ x y) x)
    (hder₂ : ∀ x y, HasDerivAt (fun x => m₂ x y) (m₃ x y) x)
    (hm₂cont : ∀ y, Continuous (fun x => m₂ x y))
    (hm₃cont : ∀ y, Continuous (fun x => m₃ x y))
    (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₃ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 := by
  rw [periodicKernel2_eq_swapped hm n, periodicKernel2_eq_swapped hm₃joint n]
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro y _
  change periodicPhase (n 1) y * periodicKernel (fun x => m x y) (n 0) = _
  rw [fourierCoeffOn_eq_third_derivative (hp y) (hp₁ y) (hp₂ y)
    (fun x => hder x y) (fun x => hder₁ x y) (fun x => hder₂ x y)
    (hm₂cont y) (hm₃cont y) hn]
  ring

/-- The norm of the complex third-derivative Fourier denominator. -/
lemma norm_fourier_denominator (n : ℤ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ =
      2 * Real.pi * |(n : ℝ)| := by
  simp [abs_of_pos Real.pi_pos]

/-- Outer third derivatives give cubic decay in `n 0`, with an explicit norm
on the period rectangle. -/
theorem norm_periodicKernel2_le_third_outer
    {m m₁ m₂ m₃ : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hm₃joint : Continuous (Function.uncurry m₃))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hp₁ : ∀ y, Function.Periodic (fun x => m₁ x y) 1)
    (hp₂ : ∀ y, Function.Periodic (fun x => m₂ x y) 1)
    (hder : ∀ x y, HasDerivAt (fun x => m x y) (m₁ x y) x)
    (hder₁ : ∀ x y, HasDerivAt (fun x => m₁ x y) (m₂ x y) x)
    (hder₂ : ∀ x y, HasDerivAt (fun x => m₂ x y) (m₃ x y) x)
    (hm₂cont : ∀ y, Continuous (fun x => m₂ x y))
    (hm₃cont : ∀ y, Continuous (fun x => m₃ x y))
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖m₃ x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤ C / (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 := by
  rw [periodicKernel2_eq_third_outer hm hm₃joint hp hp₁ hp₂ hder hder₁ hder₂
    hm₂cont hm₃cont n hn, norm_div, norm_pow, norm_fourier_denominator]
  exact div_le_div_of_nonneg_right (norm_periodicKernel2_le_of_bound C hC n)
    (by positivity)

/-- Inner third derivatives give cubic decay in `n 1`, with an explicit norm
on the period rectangle. -/
theorem norm_periodicKernel2_le_third_inner
    {m m₁ m₂ m₃ : ℝ → ℝ → ℂ}
    (hm : ∀ x, Function.Periodic (m x) 1)
    (hm₁ : ∀ x, Function.Periodic (m₁ x) 1)
    (hm₂ : ∀ x, Function.Periodic (m₂ x) 1)
    (hder : ∀ x y, HasDerivAt (m x) (m₁ x y) y)
    (hder₁ : ∀ x y, HasDerivAt (m₁ x) (m₂ x y) y)
    (hder₂ : ∀ x y, HasDerivAt (m₂ x) (m₃ x y) y)
    (hm₂cont : ∀ x, Continuous (m₂ x)) (hm₃ : ∀ x, Continuous (m₃ x))
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖m₃ x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn : n 1 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤ C / (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 := by
  rw [periodicKernel2_eq_third_inner hm hm₁ hm₂ hder hder₁ hder₂
    hm₂cont hm₃ n hn, norm_div, norm_pow, norm_fourier_denominator]
  exact div_le_div_of_nonneg_right (norm_periodicKernel2_le_of_bound C hC n)
    (by positivity)

/-- All derivative towers used for the regular two-dimensional kernel.
`mxj` means `j` derivatives in the outer coordinate, `myj` in the inner one,
and `mxyj` means `j` further inner derivatives of `mx3`. -/
structure PeriodicMixedThird
    (m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ) : Prop where
  continuous_m : Continuous (Function.uncurry m)
  continuous_mx3 : Continuous (Function.uncurry mx3)
  periodic_x_m : ∀ y, Function.Periodic (fun x => m x y) 1
  periodic_x_mx1 : ∀ y, Function.Periodic (fun x => mx1 x y) 1
  periodic_x_mx2 : ∀ y, Function.Periodic (fun x => mx2 x y) 1
  deriv_x_m : ∀ x y, HasDerivAt (fun x => m x y) (mx1 x y) x
  deriv_x_mx1 : ∀ x y, HasDerivAt (fun x => mx1 x y) (mx2 x y) x
  deriv_x_mx2 : ∀ x y, HasDerivAt (fun x => mx2 x y) (mx3 x y) x
  continuous_x_mx2 : ∀ y, Continuous (fun x => mx2 x y)
  continuous_x_mx3 : ∀ y, Continuous (fun x => mx3 x y)
  periodic_y_m : ∀ x, Function.Periodic (m x) 1
  periodic_y_my1 : ∀ x, Function.Periodic (my1 x) 1
  periodic_y_my2 : ∀ x, Function.Periodic (my2 x) 1
  deriv_y_m : ∀ x y, HasDerivAt (m x) (my1 x y) y
  deriv_y_my1 : ∀ x y, HasDerivAt (my1 x) (my2 x y) y
  deriv_y_my2 : ∀ x y, HasDerivAt (my2 x) (my3 x y) y
  continuous_y_my2 : ∀ x, Continuous (my2 x)
  continuous_y_my3 : ∀ x, Continuous (my3 x)
  periodic_y_mx3 : ∀ x, Function.Periodic (mx3 x) 1
  periodic_y_mxy1 : ∀ x, Function.Periodic (mxy1 x) 1
  periodic_y_mxy2 : ∀ x, Function.Periodic (mxy2 x) 1
  deriv_y_mx3 : ∀ x y, HasDerivAt (mx3 x) (mxy1 x y) y
  deriv_y_mxy1 : ∀ x y, HasDerivAt (mxy1 x) (mxy2 x y) y
  deriv_y_mxy2 : ∀ x y, HasDerivAt (mxy2 x) (mxy3 x y) y
  continuous_y_mxy2 : ∀ x, Continuous (mxy2 x)
  continuous_y_mxy3 : ∀ x, Continuous (mxy3 x)

/-- Exact transfer of three outer and then three inner derivatives. -/
theorem periodicKernel2_eq_third_mixed
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (n : Fin 2 → ℤ) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 mxy3 n /
      ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 *
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3) := by
  rw [periodicKernel2_eq_third_outer h.continuous_m h.continuous_mx3
    h.periodic_x_m h.periodic_x_mx1 h.periodic_x_mx2 h.deriv_x_m
    h.deriv_x_mx1 h.deriv_x_mx2 h.continuous_x_mx2 h.continuous_x_mx3 n hn0]
  rw [periodicKernel2_eq_third_inner h.periodic_y_mx3 h.periodic_y_mxy1
    h.periodic_y_mxy2 h.deriv_y_mx3 h.deriv_y_mxy1 h.deriv_y_mxy2
    h.continuous_y_mxy2 h.continuous_y_mxy3 n hn1]
  ring

/-- The joint third derivatives give simultaneous cubic decay. -/
theorem norm_periodicKernel2_le_third_mixed
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤
      C / ((2 * Real.pi * |(n 0 : ℝ)|) ^ 3 *
        (2 * Real.pi * |(n 1 : ℝ)|) ^ 3) := by
  rw [periodicKernel2_eq_third_mixed h n hn0 hn1, norm_div, norm_mul,
    norm_pow, norm_pow, norm_fourier_denominator, norm_fourier_denominator]
  exact div_le_div_of_nonneg_right (norm_periodicKernel2_le_of_bound C hC n)
    (by positivity)

/-- Cubic weight with the harmless value one at zero. -/
def cubicWeight (n : ℤ) : ℝ := if n = 0 then 1 else 1 / |(n : ℝ)| ^ 3

@[simp] lemma cubicWeight_zero : cubicWeight 0 = 1 := by simp [cubicWeight]

lemma cubicWeight_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    cubicWeight n = 1 / |(n : ℝ)| ^ 3 := by simp [cubicWeight, hn]

lemma cubicWeight_nonneg (n : ℤ) : 0 ≤ cubicWeight n := by
  rw [cubicWeight]
  split_ifs <;> positivity

lemma summable_cubicWeight : Summable cubicWeight := by
  have h := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 3)).abs
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [cubicWeight_of_ne_zero hn, Real.norm_of_nonneg (by positivity),
    abs_div, abs_one, abs_pow]

lemma summable_cubicWeight_product :
    Summable (fun n : Fin 2 → ℤ => cubicWeight (n 0) * cubicWeight (n 1)) := by
  have hqnorm : Summable (fun n : ℤ => ‖cubicWeight n‖) := by
    simpa only [Real.norm_of_nonneg (cubicWeight_nonneg _)] using summable_cubicWeight
  have hp : Summable (fun p : ℤ × ℤ => cubicWeight p.1 * cubicWeight p.2) :=
    (hqnorm.mul_norm hqnorm).of_norm
  have h := (Equiv.summable_iff (finTwoArrowEquiv ℤ)).mpr hp
  exact h

lemma norm_periodicKernel2_le_third_outer_weight
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mx3 x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤
      (C / (2 * Real.pi) ^ 3) * cubicWeight (n 0) := by
  rw [cubicWeight_of_ne_zero hn]
  calc
    ‖periodicKernel2 m n‖ ≤ C / (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
      norm_periodicKernel2_le_third_outer h.continuous_m h.continuous_mx3
        h.periodic_x_m h.periodic_x_mx1 h.periodic_x_mx2 h.deriv_x_m
        h.deriv_x_mx1 h.deriv_x_mx2 h.continuous_x_mx2 h.continuous_x_mx3
        C hC n hn
    _ = (C / (2 * Real.pi) ^ 3) * (1 / |(n 0 : ℝ)| ^ 3) := by ring

lemma norm_periodicKernel2_le_third_inner_weight
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖my3 x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn : n 1 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤
      (C / (2 * Real.pi) ^ 3) * cubicWeight (n 1) := by
  rw [cubicWeight_of_ne_zero hn]
  calc
    ‖periodicKernel2 m n‖ ≤ C / (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 :=
      norm_periodicKernel2_le_third_inner h.periodic_y_m h.periodic_y_my1
        h.periodic_y_my2 h.deriv_y_m h.deriv_y_my1 h.deriv_y_my2
        h.continuous_y_my2 h.continuous_y_my3 C hC n hn
    _ = (C / (2 * Real.pi) ^ 3) * (1 / |(n 1 : ℝ)| ^ 3) := by ring

lemma norm_periodicKernel2_le_third_mixed_weight
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (C : ℝ) (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ C)
    (n : Fin 2 → ℤ) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    ‖periodicKernel2 m n‖ ≤
      (C / (2 * Real.pi) ^ 6) * cubicWeight (n 0) * cubicWeight (n 1) := by
  rw [cubicWeight_of_ne_zero hn0, cubicWeight_of_ne_zero hn1]
  calc
    ‖periodicKernel2 m n‖ ≤
        C / ((2 * Real.pi * |(n 0 : ℝ)|) ^ 3 *
          (2 * Real.pi * |(n 1 : ℝ)|) ^ 3) :=
      norm_periodicKernel2_le_third_mixed h C hC n hn0 hn1
    _ = (C / (2 * Real.pi) ^ 6) * (1 / |(n 0 : ℝ)| ^ 3) *
        (1 / |(n 1 : ℝ)| ^ 3) := by ring

/-- **Absolute summability of the smooth periodic 2D kernel.**  Only the
literal bounds on `mx3`, `my3`, and `mxy3` over one period rectangle are
needed.  The origin is a genuine finite exception. -/
theorem summable_periodicKernel2
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (Cx Cy Cxy : ℝ)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mx3 x y‖ ≤ Cx)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖my3 x y‖ ≤ Cy)
    (hCxy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ Cxy) :
    Summable (periodicKernel2 m) := by
  let D : ℝ := |Cx| / (2 * Real.pi) ^ 3 + |Cy| / (2 * Real.pi) ^ 3 +
    |Cxy| / (2 * Real.pi) ^ 6
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hxcoef : Cx / (2 * Real.pi) ^ 3 ≤ D := by
    have hx := div_le_div_of_nonneg_right (le_abs_self Cx)
      (show 0 ≤ (2 * Real.pi) ^ 3 by positivity)
    have hy : 0 ≤ |Cy| / (2 * Real.pi) ^ 3 := by positivity
    have hxy : 0 ≤ |Cxy| / (2 * Real.pi) ^ 6 := by positivity
    dsimp [D]
    linarith
  have hycoef : Cy / (2 * Real.pi) ^ 3 ≤ D := by
    have hy := div_le_div_of_nonneg_right (le_abs_self Cy)
      (show 0 ≤ (2 * Real.pi) ^ 3 by positivity)
    have hx : 0 ≤ |Cx| / (2 * Real.pi) ^ 3 := by positivity
    have hxy : 0 ≤ |Cxy| / (2 * Real.pi) ^ 6 := by positivity
    dsimp [D]
    linarith
  have hxycoef : Cxy / (2 * Real.pi) ^ 6 ≤ D := by
    have hxy := div_le_div_of_nonneg_right (le_abs_self Cxy)
      (show 0 ≤ (2 * Real.pi) ^ 6 by positivity)
    have hx : 0 ≤ |Cx| / (2 * Real.pi) ^ 3 := by positivity
    have hy : 0 ≤ |Cy| / (2 * Real.pi) ^ 3 := by positivity
    dsimp [D]
    linarith
  have hg : Summable (fun n : Fin 2 → ℤ =>
      D * cubicWeight (n 0) * cubicWeight (n 1)) := by
    simpa only [mul_assoc] using summable_cubicWeight_product.mul_left D
  apply Summable.of_norm_bounded_eventually hg
  filter_upwards [eventually_cofinite_ne (0 : Fin 2 → ℤ)] with n hn
  by_cases hn0 : n 0 = 0
  · have hn1 : n 1 ≠ 0 := by
      intro hn1
      apply hn
      funext i
      fin_cases i
      · simpa using hn0
      · simpa using hn1
    calc
      ‖periodicKernel2 m n‖ ≤
          (Cy / (2 * Real.pi) ^ 3) * cubicWeight (n 1) :=
        norm_periodicKernel2_le_third_inner_weight h Cy hCy n hn1
      _ ≤ D * cubicWeight (n 1) :=
        mul_le_mul_of_nonneg_right hycoef (cubicWeight_nonneg _)
      _ = D * cubicWeight (n 0) * cubicWeight (n 1) := by
        rw [hn0, cubicWeight_zero]
        ring
  · by_cases hn1 : n 1 = 0
    · calc
        ‖periodicKernel2 m n‖ ≤
            (Cx / (2 * Real.pi) ^ 3) * cubicWeight (n 0) :=
          norm_periodicKernel2_le_third_outer_weight h Cx hCx n hn0
        _ ≤ D * cubicWeight (n 0) :=
          mul_le_mul_of_nonneg_right hxcoef (cubicWeight_nonneg _)
        _ = D * cubicWeight (n 0) * cubicWeight (n 1) := by
          rw [hn1, cubicWeight_zero]
          ring
    · calc
        ‖periodicKernel2 m n‖ ≤
            (Cxy / (2 * Real.pi) ^ 6) * cubicWeight (n 0) * cubicWeight (n 1) :=
          norm_periodicKernel2_le_third_mixed_weight h Cxy hCxy n hn0 hn1
        _ ≤ D * cubicWeight (n 0) * cubicWeight (n 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hxycoef (cubicWeight_nonneg _))
            (cubicWeight_nonneg _)

/-- Truncated discrete convolution over a finite set of input sites. -/
def finiteKernelConvolution (K f : (Fin 2 → ℤ) → ℂ)
    (s : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) : ℂ :=
  ∑ j ∈ s, K (n - j) * f j

/-- An `ℓ¹` kernel bounded-operator estimate for every finite convolution
truncation, uniformly in the output site and the truncation. -/
theorem norm_finiteKernelConvolution_le
    {K : (Fin 2 → ℤ) → ℂ} (hK : Summable K)
    (f : (Fin 2 → ℤ) → ℂ) (s : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) :
    ‖finiteKernelConvolution K f s n‖ ≤
      (∑' k, ‖K k‖) * ∑ j ∈ s, ‖f j‖ := by
  have hKnorm : Summable (fun k => ‖K k‖) := hK.norm
  unfold finiteKernelConvolution
  calc
    ‖∑ j ∈ s, K (n - j) * f j‖ ≤ ∑ j ∈ s, ‖K (n - j) * f j‖ :=
      norm_sum_le s _
    _ ≤ ∑ j ∈ s, (∑' k, ‖K k‖) * ‖f j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hKnorm.le_tsum (n - j) (fun k _ => norm_nonneg (K k))) (norm_nonneg _)
    _ = (∑' k, ‖K k‖) * ∑ j ∈ s, ‖f j‖ := by
      rw [Finset.mul_sum]

/-- The finite convolution estimate specialized to the smooth periodic 2D
Fourier kernel, with exactly the same derivative hypotheses as summability. -/
theorem norm_finiteKernelConvolution_periodicKernel2_le
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (Cx Cy Cxy : ℝ)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mx3 x y‖ ≤ Cx)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖my3 x y‖ ≤ Cy)
    (hCxy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ Cxy)
    (f : (Fin 2 → ℤ) → ℂ) (s : Finset (Fin 2 → ℤ)) (n : Fin 2 → ℤ) :
    ‖finiteKernelConvolution (periodicKernel2 m) f s n‖ ≤
      (∑' k, ‖periodicKernel2 m k‖) * ∑ j ∈ s, ‖f j‖ :=
  norm_finiteKernelConvolution_le
    (summable_periodicKernel2 h Cx Cy Cxy hCx hCy hCxy) f s n

end

end DiscreteMikhlin
