import Mathlib.MeasureTheory.Integral.Prod
import SquareIce.Analysis.Multipliers.DiscreteMikhlin

/-!
# The smooth two-dimensional periodic Mikhlin kernel

This file develops the `d = 2`, three-partial-derivative kernel estimate used in
the regular (`C^{d+1}` periodic) part of Amri--Kerfaf Theorem 2.8.  It builds on
`DiscreteMikhlin`, does not invoke the singular Calderón--Zygmund part, and
makes every periodicity and derivative hypothesis explicit.

Original Lean code authored for this formalization; mathematical source:
https://arxiv.org/abs/1901.02924v1, Theorems 2.7 and 2.8.
-/

open scoped BigOperators Topology Real ComplexConjugate
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

set_option maxHeartbeats 800000

/-- One integration by parts on a period. -/
theorem fourierCoeffOn_eq_derivative
    {m m₁ : ℝ → ℂ} (hm : Function.Periodic m 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x) (hm₁ : Continuous m₁)
    {n : ℤ} (hn : n ≠ 0) :
    periodicKernel m n = periodicKernel m₁ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) := by
  have hm_end : m 1 = m 0 := by simpa using hm 0
  have h := fourierCoeffOn_of_hasDerivAt
    (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hder x) (hm₁.intervalIntegrable 0 1)
  rw [hm_end] at h
  norm_num at h
  unfold periodicKernel
  rw [h]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  simp

/-- Three integrations by parts on a period, with exact constants and signs. -/
theorem fourierCoeffOn_eq_third_derivative
    {m m₁ m₂ m₃ : ℝ → ℂ}
    (hm : Function.Periodic m 1) (hm₁ : Function.Periodic m₁ 1)
    (hm₂ : Function.Periodic m₂ 1)
    (hder : ∀ x, HasDerivAt m (m₁ x) x)
    (hder₁ : ∀ x, HasDerivAt m₁ (m₂ x) x)
    (hder₂ : ∀ x, HasDerivAt m₂ (m₃ x) x)
    (hm₂cont : Continuous m₂) (hm₃ : Continuous m₃) {n : ℤ} (hn : n ≠ 0) :
    periodicKernel m n = periodicKernel m₃ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 3 := by
  have h₂ := fourierCoeffOn_eq_second_derivative hm hm₁ hder hder₁ hm₂cont hn
  have h₁ := fourierCoeffOn_eq_derivative hm₂ hder₂ hm₃ hn
  change periodicKernel m n = periodicKernel m₂ n /
    (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2 at h₂
  rw [h₂, h₁]
  field_simp

/-- The complex phase with the sign convention of `periodicKernel`. -/
def periodicPhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ))

/-- The Fourier kernel of a function of two real variables, written as the
actual iterated period integral.  The outer coordinate is `n 0` and the inner
coordinate is `n 1`. -/
def periodicKernel2 (m : ℝ → ℝ → ℂ) (n : Fin 2 → ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, periodicPhase (n 0) x * periodicKernel (m x) (n 1)

/-- Expanded iterated-integral formula for `periodicKernel2`. -/
theorem periodicKernel2_eq_iterated (m : ℝ → ℝ → ℂ) (n : Fin 2 → ℤ) :
    periodicKernel2 m n = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      periodicPhase (n 0) x * (periodicPhase (n 1) y * m x y) := by
  unfold periodicKernel2
  apply intervalIntegral.integral_congr
  intro x _
  change periodicPhase (n 0) x * periodicKernel (m x) (n 1) = _
  rw [periodicKernel_eq_exp_integral]
  rw [← intervalIntegral.integral_const_mul]
  rfl

@[fun_prop] theorem continuous_periodicPhase (n : ℤ) : Continuous (periodicPhase n) := by
  unfold periodicPhase
  fun_prop

/-- Fubini changes the order of the two period integrals. -/
theorem periodicKernel2_eq_swapped {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (n : Fin 2 → ℤ) :
    periodicKernel2 m n = ∫ y in (0 : ℝ)..1,
      periodicPhase (n 1) y * periodicKernel (fun x => m x y) (n 0) := by
  let f : ℝ → ℝ → ℂ := fun x y =>
    periodicPhase (n 0) x * (periodicPhase (n 1) y * m x y)
  have hfcont : Continuous (Function.uncurry f) := by
    apply Continuous.mul
    · exact (continuous_periodicPhase (n 0)).comp continuous_fst
    · apply Continuous.mul
      · exact (continuous_periodicPhase (n 1)).comp continuous_snd
      · exact hm
  have hInt : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
        (volume.restrict (Set.uIoc (0 : ℝ) 1))) := by
    simp only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [Measure.prod_restrict]
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hInt' := ContinuousOn.integrableOn_compact (μ := volume) hK hfcont.continuousOn
    exact hInt'.mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    periodicKernel2 m n = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y :=
      periodicKernel2_eq_iterated m n
    _ = ∫ x in Set.uIoc (0 : ℝ) 1, ∫ y in Set.uIoc (0 : ℝ) 1, f x y := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ y in Set.uIoc (0 : ℝ) 1, ∫ x in Set.uIoc (0 : ℝ) 1, f x y :=
      MeasureTheory.integral_integral_swap hInt
    _ = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f x y := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ y in (0 : ℝ)..1,
        periodicPhase (n 1) y * periodicKernel (fun x => m x y) (n 0) := by
      apply intervalIntegral.integral_congr
      intro y _
      change (∫ x in (0 : ℝ)..1, f x y) =
        periodicPhase (n 1) y * periodicKernel (fun x => m x y) (n 0)
      rw [periodicKernel_eq_exp_integral]
      dsimp [f, periodicPhase]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring

/-- The phase is a unimodular Fourier character. -/
theorem periodicPhase_eq_fourier (n : ℤ) (x : ℝ) :
    periodicPhase n x = fourier (-n) (x : AddCircle (1 : ℝ)) := by
  rw [periodicPhase, fourier_coe_apply]
  congr 1
  push_cast
  ring

@[simp] theorem norm_periodicPhase (n : ℤ) (x : ℝ) : ‖periodicPhase n x‖ = 1 := by
  rw [periodicPhase_eq_fourier]
  exact Circle.norm_coe _

/-- A uniform bound over one period bounds a one-dimensional Fourier kernel.
No holomorphic or probabilistic assumption is involved. -/
theorem norm_periodicKernel_le_of_bound {m : ℝ → ℂ} (C : ℝ)
    (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖m x‖ ≤ C) (n : ℤ) :
    ‖periodicKernel m n‖ ≤ C := by
  rw [periodicKernel_eq_integral]
  calc
    ‖∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 : ℝ)) * m x‖ ≤
        C * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [norm_mul, show ‖fourier (-n) (x : AddCircle (1 : ℝ))‖ = 1 by
        exact Circle.norm_coe _, one_mul]
      exact hC x hx
    _ = C := by norm_num

/-- Rectangle sup bounds give a uniform bound for the two-dimensional kernel. -/
theorem norm_periodicKernel2_le_of_bound {m : ℝ → ℝ → ℂ} (C : ℝ)
    (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖m x y‖ ≤ C) (n : Fin 2 → ℤ) : ‖periodicKernel2 m n‖ ≤ C := by
  unfold periodicKernel2
  calc
    ‖∫ x in (0 : ℝ)..1, periodicPhase (n 0) x * periodicKernel (m x) (n 1)‖ ≤
        C * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [norm_mul, norm_periodicPhase, one_mul]
      exact norm_periodicKernel_le_of_bound C
        (fun y hy => hC x hx y hy) (n 1)
    _ = C := by norm_num

/-- Third partial derivatives in the inner (`Fin 2` index `1`) coordinate
transfer exactly to the Fourier multiplier, fiber by fiber. -/
theorem periodicKernel2_eq_third_inner
    {m m₁ m₂ m₃ : ℝ → ℝ → ℂ}
    (hm : ∀ x, Function.Periodic (m x) 1)
    (hm₁ : ∀ x, Function.Periodic (m₁ x) 1)
    (hm₂ : ∀ x, Function.Periodic (m₂ x) 1)
    (hder : ∀ x y, HasDerivAt (m x) (m₁ x y) y)
    (hder₁ : ∀ x y, HasDerivAt (m₁ x) (m₂ x y) y)
    (hder₂ : ∀ x y, HasDerivAt (m₂ x) (m₃ x y) y)
    (hm₂cont : ∀ x, Continuous (m₂ x)) (hm₃ : ∀ x, Continuous (m₃ x))
    (n : Fin 2 → ℤ) (hn : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₃ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 := by
  unfold periodicKernel2
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  change periodicPhase (n 0) x * periodicKernel (m x) (n 1) = _
  rw [fourierCoeffOn_eq_third_derivative (hm x) (hm₁ x) (hm₂ x)
    (hder x) (hder₁ x) (hder₂ x) (hm₂cont x) (hm₃ x) hn]
  ring

end

end DiscreteMikhlin
