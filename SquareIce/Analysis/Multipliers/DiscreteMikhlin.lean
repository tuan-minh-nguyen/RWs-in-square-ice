import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

set_option maxHeartbeats 800000

/-!
# A smooth periodic input to the discrete Mikhlin theorem

This module proves the one-dimensional `C²` periodic case of the kernel step in
Amri--Kerfaf, *On the translation invariant operators in `ℓ^p(ℤ^d)`*,
arXiv:1901.02924v1, Theorem 2.7.  Theorem 2.8 uses this regular case after
cutting off the origin.  We prove an exact two-integration-by-parts formula,
an explicit quadratic Fourier-coefficient decay estimate, and summability of
the resulting kernel on `ℤ`.

This is not the singular, finite-dimensional Theorem 2.8 and no `ℓ^p`
boundedness assertion is made here.  The derivative witnesses `m₁` and `m₂`
are explicit so that the result can also be used without choosing `deriv`.

Source consulted: https://arxiv.org/abs/1901.02924v1 (Theorem 2.7 and the
opening of the proof of Theorem 2.8).  The Lean code in this file is original
code authored for this formalization; no source code was copied from the paper.
-/

open scoped BigOperators Topology Real ComplexConjugate
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

/-- The normalized Fourier coefficient of `m` on one period, with the sign
convention `exp (-2π i n x)` used by `fourierCoeffOn`. -/
def periodicKernel (m : ℝ → ℂ) (n : ℤ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) m n

/-- Twice integration by parts on a period.  Only `m` and its first derivative
need endpoint compatibility; the second derivative is only required to be
continuous. -/
theorem fourierCoeffOn_eq_second_derivative
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) {n : ℤ} (hn : n ≠ 0) :
    periodicKernel m n =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) m₂ n /
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 := by
  have hm₁cont : Continuous m₁ := continuous_iff_continuousAt.mpr fun x =>
    (hder₁ x).continuousAt
  have hm_end : m 1 = m 0 := by simpa using hm 0
  have hm₁_end : m₁ 1 = m₁ 0 := by simpa using hm₁ 0
  have h₁ := fourierCoeffOn_of_hasDerivAt
    (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hder x) (hm₁cont.intervalIntegrable 0 1)
  have h₂ := fourierCoeffOn_of_hasDerivAt
    (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hder₁ x) (hm₂.intervalIntegrable 0 1)
  rw [hm_end] at h₁
  rw [hm₁_end] at h₂
  norm_num at h₁ h₂
  unfold periodicKernel
  rw [h₁, h₂]
  field_simp
  ring_nf
  rw [Complex.I_pow_four, one_mul]

/-- The integral of the second derivative controls every nonzero Fourier
coefficient with an explicit `|n|⁻²` loss. -/
theorem norm_periodicKernel_le
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) {n : ℤ} (hn : n ≠ 0) :
    ‖periodicKernel m n‖ ≤
      (∫ x in (0 : ℝ)..1, ‖m₂ x‖) / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
  rw [fourierCoeffOn_eq_second_derivative hm hm₁ hder hder₁ hm₂ hn, norm_div,
    norm_pow]
  have hcoef : ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) m₂ n‖ ≤
      ∫ x in (0 : ℝ)..1, ‖m₂ x‖ := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    calc
      ‖∫ x in (0 : ℝ)..1,
          fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ ≤
          ∫ x in (0 : ℝ)..1,
            ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ x in (0 : ℝ)..1, ‖m₂ x‖ := by
        apply intervalIntegral.integral_congr
        intro x _
        change ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * m₂ x‖ = ‖m₂ x‖
        rw [norm_mul, show ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ))‖ = 1 by
          exact Circle.norm_coe _, one_mul]
  have hden : ‖(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))‖ =
      2 * Real.pi * |(n : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [hden]
  exact div_le_div_of_nonneg_right hcoef (sq_nonneg _)

/-- **Absolute summability of the smooth one-dimensional periodic kernel.**
The comparison uses the genuine integer `2`-series; the zero frequency is a
finite exception, so no artificial bound at `n = 0` is needed. -/
theorem summable_periodicKernel
    {m m₁ m₂ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hm₂ : Continuous m₂) : Summable (periodicKernel m) := by
  let D : ℝ := ∫ x in (0 : ℝ)..1, ‖m₂ x‖
  let g : ℤ → ℝ := fun n =>
    (D / (2 * Real.pi) ^ 2) * (1 / (n : ℝ) ^ 2)
  have hg : Summable g := by
    exact (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
  apply Summable.of_norm_bounded_eventually hg
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have h := norm_periodicKernel_le hm hm₁ hder hder₁ hm₂ hn
  change ‖periodicKernel m n‖ ≤ g n
  rw [show g n = D / (2 * Real.pi * |(n : ℝ)|) ^ 2 by
    dsimp [g]
    rw [mul_pow, mul_pow, sq_abs]
    ring]
  exact h

/-- Differentiation preserves one-periodicity.  This is the small chain-rule
step needed to pass from a periodic `C²` function to derivative witnesses. -/
theorem periodic_deriv {m : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hd : Differentiable ℝ m) :
    Function.Periodic (deriv m) 1 := by
  intro x
  have hinner : HasDerivAt (fun y : ℝ => y + 1) 1 x := by
    simpa using (hasDerivAt_id x).add_const 1
  have hshift : HasDerivAt (fun y => m (y + 1)) (deriv m (x + 1)) x := by
    simpa [Function.comp_def] using (hd (x + 1)).hasDerivAt.scomp x hinner
  have heq : (fun y => m (y + 1)) = m := funext hm
  rw [heq] at hshift
  exact hshift.deriv.symm

/-- The kernel is literally the normalized integral appearing in the proof of
Amri--Kerfaf Theorem 2.7. -/
theorem periodicKernel_eq_integral (m : ℝ → ℂ) (n : ℤ) :
    periodicKernel m n = ∫ x in (0 : ℝ)..1,
      fourier (-n) (x : AddCircle (1 : ℝ)) * m x := by
  rw [periodicKernel, fourierCoeffOn_eq_integral]
  norm_num

/-- Exponential form of `periodicKernel_eq_integral`. -/
theorem periodicKernel_eq_exp_integral (m : ℝ → ℂ) (n : ℤ) :
    periodicKernel m n = ∫ x in (0 : ℝ)..1,
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) * m x := by
  rw [periodicKernel_eq_integral]
  apply intervalIntegral.integral_congr
  intro x _
  change fourier (-n) (x : AddCircle (1 : ℝ)) * m x = _
  rw [fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- The exact coefficient identity under the literal periodic `C²` hypotheses. -/
theorem fourierCoeffOn_contDiff_eq_second_derivative
    {m : ℝ → ℂ} (hm : Function.Periodic m 1) (hmcont : ContDiff ℝ 2 m)
    {n : ℤ} (hn : n ≠ 0) :
    periodicKernel m n =
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (deriv (deriv m)) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 := by
  have hd : Differentiable ℝ m := hmcont.differentiable (by norm_num)
  have hd₁ : ContDiff ℝ 1 (deriv m) := hmcont.deriv'
  exact fourierCoeffOn_eq_second_derivative hm (periodic_deriv hm hd)
    (fun x => (hd x).hasDerivAt)
    (fun x => (hmcont.differentiable_deriv_two x).hasDerivAt)
    hd₁.continuous_deriv_one hn

/-- Quadratic coefficient decay under the literal periodic `C²` hypotheses. -/
theorem norm_periodicKernel_contDiff_le
    {m : ℝ → ℂ} (hm : Function.Periodic m 1) (hmcont : ContDiff ℝ 2 m)
    {n : ℤ} (hn : n ≠ 0) :
    ‖periodicKernel m n‖ ≤
      (∫ x in (0 : ℝ)..1, ‖deriv (deriv m) x‖) /
        (2 * Real.pi * |(n : ℝ)|) ^ 2 := by
  have hd : Differentiable ℝ m := hmcont.differentiable (by norm_num)
  have hd₁ : ContDiff ℝ 1 (deriv m) := hmcont.deriv'
  exact norm_periodicKernel_le hm (periodic_deriv hm hd)
    (fun x => (hd x).hasDerivAt)
    (fun x => (hmcont.differentiable_deriv_two x).hasDerivAt)
    hd₁.continuous_deriv_one hn

/-- **The one-dimensional smooth periodic Mikhlin kernel is in `ℓ¹(ℤ)`.** -/
theorem summable_periodicKernel_contDiff
    {m : ℝ → ℂ} (hm : Function.Periodic m 1) (hmcont : ContDiff ℝ 2 m) :
    Summable (periodicKernel m) := by
  have hd : Differentiable ℝ m := hmcont.differentiable (by norm_num)
  have hd₁ : ContDiff ℝ 1 (deriv m) := hmcont.deriv'
  exact summable_periodicKernel hm (periodic_deriv hm hd)
    (fun x => (hd x).hasDerivAt)
    (fun x => (hmcont.differentiable_deriv_two x).hasDerivAt)
    hd₁.continuous_deriv_one

end

end DiscreteMikhlin
