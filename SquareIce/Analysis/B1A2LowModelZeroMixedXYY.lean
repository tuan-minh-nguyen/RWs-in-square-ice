import SquareIce.Analysis.B1A2LowModelZeroInnerUncut
import SquareIce.Analysis.B1A2LowModelZeroCutoffHigher

/-!
# The complete mixed `XYY` third residual

This file keeps the two axes in `XYY = ∂x ∂y²` literal. In particular, the
five cutoff summands use `Dyy, Dxy, Dy, Dx, R`, in that order. The cutoff
identities are proved directly from `sin²(πx) + sin²(πy)`; no symmetry of the
Riesz kernel is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

set_option maxHeartbeats 800000

namespace SquareIce.MassiveMultiplier.XYY

noncomputable section
open DiscreteMikhlin

/-- First radial derivative in the second coordinate. -/
lemma hasDerivAt_rho_y (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowCutoffRho x t)
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)) y := by
  have h := (hasDerivAt_sin_pi_mul y).mul (hasDerivAt_sin_pi_mul y)
  have hc : HasDerivAt (fun _ : ℝ => Real.sin (Real.pi * x) ^ 2) 0 y :=
    hasDerivAt_const y _
  have hh := hc.add h
  unfold b1A2LowCutoffRho
  convert hh using 1 <;>
    first | rfl | (funext t; simp [pow_two]) | ring

lemma hasDerivAt_high_y (j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowDyadicHighCutoffReal j x t)
      (deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)))) y := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition
        (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)))
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) :=
    (hs.differentiable (by simp)).differentiableAt.hasDerivAt
  have hq := ((hasDerivAt_rho_y x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  unfold b1A2LowDyadicHighCutoffReal
  convert hS.comp y hq using 1 <;> rfl

/-- Literal first `y`-derivative of one dyadic cutoff. -/
lemma partialY_cutoff_formula (j : ℕ) :
    partialY (b1A2LowDyadicCutoff j) = fun x y =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))) : ℝ) : ℂ) := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_b1A2LowDyadicCutoff j).differentiable (by simp))]
  have hreal := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_high_y j x y)
  have hc := hreal.ofReal_comp
  unfold b1A2LowDyadicCutoff b1A2LowDyadicCutoffReal
  simp only [Pi.sub_apply] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma abs_scaled_rho_y_le_of_shell {j : ℕ} {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    |8 * (4 : ℝ) ^ j *
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| ≤
      4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := by
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    positivity
  have hrhoq : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < ((2 : ℝ) ^ j) ^ 2)).2
    rw [← four_pow_eq_two_pow_sq]
    simpa only [mul_comm] using hρ
  have hBsq : (Real.sqrt 3 / (4 * (2 : ℝ) ^ j)) ^ 2 =
      (3 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hq.ne']
    ring
  have hsqrt : Real.sqrt (b1A2LowCutoffRho x y) ≤
      Real.sqrt 3 / (4 * (2 : ℝ) ^ j) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [hBsq]
    exact hrhoq
  have hsin : |Real.sin (Real.pi * y)| ≤ Real.sqrt (b1A2LowCutoffRho x y) := by
    have hle : Real.sin (Real.pi * y) ^ 2 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
    calc
      |Real.sin (Real.pi * y)| = Real.sqrt (Real.sin (Real.pi * y) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (b1A2LowCutoffRho x y) := Real.sqrt_le_sqrt hle
  calc
    _ = 8 * (4 : ℝ) ^ j *
        |2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ j)]
    _ ≤ 8 * (4 : ℝ) ^ j *
        (2 * Real.pi * Real.sqrt (b1A2LowCutoffRho x y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        |2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y)| =
            (2 * Real.pi) * |Real.sin (Real.pi * y)| * |Real.cos (Real.pi * y)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        _ ≤ (2 * Real.pi) * Real.sqrt (b1A2LowCutoffRho x y) * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
        _ = 2 * Real.pi * Real.sqrt (b1A2LowCutoffRho x y) := by ring
    _ ≤ 8 * (4 : ℝ) ^ j *
        (2 * Real.pi * (Real.sqrt 3 / (4 * (2 : ℝ) ^ j))) := by gcongr
    _ = 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      field_simp [hq.ne']
      ring

lemma norm_partialY_cutoff_le_of_shell {C1 : ℝ}
    (hC10 : 0 ≤ C1) (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (b1A2LowDyadicCutoff j) x y‖ ≤
      4 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j := by
  have hA := abs_scaled_rho_y_le_of_shell hρ
  rw [partialY_cutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |-(deriv Real.smoothTransition _ *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))| =
        |deriv Real.smoothTransition _| *
          |8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| := by
      rw [abs_neg, abs_mul]
    _ ≤ C1 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) := by
      gcongr
      exact hC1 _
    _ = 4 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j := by ring

lemma partialY_cutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialY (b1A2LowDyadicCutoff j) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h1 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 1) (by norm_num) ht
  have h1' : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [← iteratedDeriv_one]
    exact h1
  rw [partialY_cutoff_formula]
  dsimp only
  rw [h1']
  simp

lemma partialY_sub_of_contDiff {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (fun x y => f x y - g x y) = fun x y => partialY f x y - partialY g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y - g x y)) :=
    (hf.sub hg).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  rw [show (fun t => f x t - g x t) = (fun t => f x t) - (fun t => g x t) by
    funext t; rfl]
  exact ((hasDerivAt_partialY (hf.differentiable (by simp)) x y).sub
    (hasDerivAt_partialY (hg.differentiable (by simp)) x y)).deriv

lemma partialY_cutoff_sub_formula (j : ℕ) :
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) = fun x y =>
      partialY (b1A2LowDyadicCutoff j) x y -
        partialY (b1A2LowDyadicCutoff (j + 1)) x y :=
  partialY_sub_of_contDiff (contDiff_b1A2LowDyadicCutoff j)
    (contDiff_b1A2LowDyadicCutoff (j + 1))

lemma norm_partialY_cutoff_sub_le_of_mem_annulus {C1 : ℝ}
    (hC10 : 0 ≤ C1) (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y‖ ≤
      12 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j := by
  rw [partialY_cutoff_sub_formula j]
  have hj := norm_partialY_cutoff_le_of_shell hC10 hC1 j hm.1
  have hnext : ‖partialY (b1A2LowDyadicCutoff (j + 1)) x y‖ ≤
      8 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialY_cutoff_le_of_shell hC10 hC1 (j + 1) hn
      rw [pow_succ] at h
      nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos]
    · have hzero := partialY_cutoff_eq_zero_of_outer (j + 1) (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.pi_pos])


/-- Literal second `y`-derivative of one dyadic cutoff. -/
lemma partialYY_cutoff_formula (j : ℕ) :
    partialY (partialY (b1A2LowDyadicCutoff j)) = fun x y =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) ^ 2 +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * v) * Real.cos (Real.pi * v))))) : ℝ) : ℂ))) := by
    rw [← partialY_cutoff_formula]
    exact (contDiff_partialY hj).differentiable (by simp)
  rw [partialY_cutoff_formula, partialY_eq_deriv hd]
  have hq := ((hasDerivAt_rho_y x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp y hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS
  have hρ := (hasDerivAt_b1A2LowCutoffRho_xx y y).const_mul (8 * (4 : ℝ) ^ j)
  have hc := (hS.mul hρ).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialYY_cutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialY (partialY (b1A2LowDyadicCutoff j)) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  have h1 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 1) (by norm_num) ht
  have h1' : deriv Real.smoothTransition
      (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) = 0 := by
    rw [← iteratedDeriv_one]
    exact h1
  rw [partialYY_cutoff_formula]
  simp only [h2, h1', zero_mul, mul_zero, add_zero, neg_zero, Complex.ofReal_zero]

lemma norm_partialYY_cutoff_le_of_shell {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialY (b1A2LowDyadicCutoff j)) x y‖ ≤
      (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  have hA := abs_scaled_rho_y_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_xx_le j y
  rw [partialYY_cutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |-(iteratedDeriv 2 Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) ^ 2 +
        deriv Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))))| ≤
        |iteratedDeriv 2 Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) ^ 2| +
        |deriv Real.smoothTransition _ *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2)))| := by
      exact (abs_neg _).trans_le (abs_add_le _ _)
    _ = |iteratedDeriv 2 Real.smoothTransition _| *
          |8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| ^ 2 +
        |deriv Real.smoothTransition _| *
          |8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))| := by
      rw [abs_mul, abs_mul, abs_pow]
    _ ≤ C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) ^ 2 +
          C1 * (16 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      gcongr
      · exact hC2 _
      · exact hC1 _
    _ = (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

lemma partialYY_cutoff_sub_formula (j : ℕ) :
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) = fun x y =>
      partialY (partialY (b1A2LowDyadicCutoff j)) x y -
        partialY (partialY (b1A2LowDyadicCutoff (j + 1))) x y := by
  rw [partialY_cutoff_sub_formula]
  exact partialY_sub_of_contDiff (contDiff_partialY (contDiff_b1A2LowDyadicCutoff j))
    (contDiff_partialY (contDiff_b1A2LowDyadicCutoff (j + 1)))

lemma norm_partialYY_cutoff_sub_le_of_mem_annulus {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  rw [partialYY_cutoff_sub_formula j]
  have hj := norm_partialYY_cutoff_le_of_shell hC10 hC20 hC1 hC2 j hm.1
  have hnext : ‖partialY (partialY (b1A2LowDyadicCutoff (j + 1))) x y‖ ≤
      4 * ((48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialYY_cutoff_le_of_shell hC10 hC20 hC1 hC2 (j + 1) hn
      rw [show (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialYY_cutoff_eq_zero_of_outer (j + 1) (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith [sq_nonneg Real.pi])


/-- The mixed second cutoff derivative. The `S'` term vanishes because the
radial variable has identically zero mixed derivative. -/
lemma partialXY_cutoff_formula (j : ℕ) :
    partialX (partialY (b1A2LowDyadicCutoff j)) = fun x y =>
      (((-(iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      (((-(deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * v) * Real.cos (Real.pi * v))))) : ℝ) : ℂ))) := by
    rw [← partialY_cutoff_formula]
    exact (contDiff_partialY hj).differentiable (by simp)
  rw [partialY_cutoff_formula, partialX_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_x x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS
  have hρy : HasDerivAt (fun _ : ℝ => 8 * (4 : ℝ) ^ j *
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) 0 x :=
    hasDerivAt_const x _
  have hc := (hS.mul hρy).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialXY_cutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialX (partialY (b1A2LowDyadicCutoff j)) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  rw [partialXY_cutoff_formula]
  simp only [h2, zero_mul, neg_zero, Complex.ofReal_zero]

lemma norm_partialXY_cutoff_le_of_shell {C2 : ℝ}
    (hC20 : 0 ≤ C2) (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialY (b1A2LowDyadicCutoff j)) x y‖ ≤
      48 * C2 * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  have hAx := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hAy := abs_scaled_rho_y_le_of_shell hρ
  rw [partialXY_cutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  calc
    |-(iteratedDeriv 2 Real.smoothTransition _ *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
        (8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))))| =
      |iteratedDeriv 2 Real.smoothTransition _| *
        |8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))| *
        |8 * (4 : ℝ) ^ j *
          (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))| := by
      rw [abs_neg, abs_mul, abs_mul]
    _ ≤ C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
        (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) := by
      gcongr
      exact hC2 _
    _ = 48 * C2 * Real.pi ^ 2 * (4 : ℝ) ^ j := by
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

lemma partialXY_cutoff_sub_formula (j : ℕ) :
    partialX (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) = fun x y =>
      partialX (partialY (b1A2LowDyadicCutoff j)) x y -
        partialX (partialY (b1A2LowDyadicCutoff (j + 1))) x y := by
  rw [partialY_cutoff_sub_formula]
  exact partialX_sub_of_contDiff (contDiff_partialY (contDiff_b1A2LowDyadicCutoff j))
    (contDiff_partialY (contDiff_b1A2LowDyadicCutoff (j + 1)))

lemma norm_partialXY_cutoff_sub_le_of_mem_annulus {C2 : ℝ}
    (hC20 : 0 ≤ C2) (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      5 * (48 * C2) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  rw [partialXY_cutoff_sub_formula j]
  have hj := norm_partialXY_cutoff_le_of_shell hC20 hC2 j hm.1
  have hnext : ‖partialX (partialY (b1A2LowDyadicCutoff (j + 1))) x y‖ ≤
      4 * (48 * C2 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialXY_cutoff_le_of_shell hC20 hC2 (j + 1) hn
      rw [show (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialXY_cutoff_eq_zero_of_outer (j + 1) (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith [sq_nonneg Real.pi])

/-- The literal third `x y y` cutoff derivative. Both potentially missing
terms vanish since `ρₓᵧᵧ = 0` and `ρₓᵧ = 0`. -/
lemma partialXYY_cutoff_formula (j : ℕ) :
    partialX (partialY (partialY (b1A2LowDyadicCutoff j))) = fun x y =>
      ((-((iteratedDeriv 3 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) ^ 2 +
        iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))))) : ℝ) : ℂ) := by
  funext x y
  have hj := contDiff_b1A2LowDyadicCutoff j
  have hd : Differentiable ℝ (Function.uncurry (fun u v =>
      ((-((iteratedDeriv 2 Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi * Real.sin (Real.pi * v) * Real.cos (Real.pi * v))) ^ 2 +
        deriv Real.smoothTransition
          (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho u v - (1 / 2 : ℝ)) *
          (8 * (4 : ℝ) ^ j *
            (2 * Real.pi ^ 2 *
              (Real.cos (Real.pi * v) ^ 2 - Real.sin (Real.pi * v) ^ 2))))) : ℝ) : ℂ))) := by
    rw [← partialYY_cutoff_formula]
    exact (contDiff_partialY (contDiff_partialY hj)).differentiable (by simp)
  rw [partialYY_cutoff_formula, partialX_eq_deriv hd]
  have hq := ((hasDerivAt_b1A2LowCutoffRho_x x y).const_mul
    (8 * (4 : ℝ) ^ j)).sub_const (1 / 2 : ℝ)
  have hS1 := (hasDerivAt_iteratedDeriv_smoothTransition 1
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  have hS2 := (hasDerivAt_iteratedDeriv_smoothTransition 2
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))).comp x hq
  simp only [Function.comp_def, iteratedDeriv_one, Nat.reduceAdd] at hS1 hS2
  have hρx := (hasDerivAt_b1A2LowCutoffRho_x x y).const_mul (8 * (4 : ℝ) ^ j)
  have hρy : HasDerivAt (fun _ : ℝ => 8 * (4 : ℝ) ^ j *
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))) 0 x :=
    hasDerivAt_const x _
  have hρyy : HasDerivAt (fun _ : ℝ => 8 * (4 : ℝ) ^ j *
      (2 * Real.pi ^ 2 *
        (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))) 0 x :=
    hasDerivAt_const x _
  have hc := ((hS2.mul (hρy.pow 2)).add (hS1.mul hρyy)).neg.ofReal_comp
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at hc
  rw [hc.deriv]
  push_cast
  ring

lemma partialXYY_cutoff_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    partialX (partialY (partialY (b1A2LowDyadicCutoff j))) x y = 0 := by
  have ht : 1 < 8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ) := by
    nlinarith
  have h3 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 3) (by norm_num) ht
  have h2 := iteratedDeriv_smoothTransition_eq_zero_of_one_lt (n := 2) (by norm_num) ht
  rw [partialXYY_cutoff_formula]
  simp only [h3, h2, zero_mul, add_zero, neg_zero, Complex.ofReal_zero]

lemma norm_partialXYY_cutoff_le_of_shell {C2 C3 : ℝ}
    (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ}
    (hρ : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialY (partialY (b1A2LowDyadicCutoff j))) x y‖ ≤
      (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by
  have hAx := abs_scaled_b1A2LowCutoffRho_x_le_of_shell hρ
  have hAy := abs_scaled_rho_y_le_of_shell hρ
  have hB := abs_scaled_b1A2LowCutoffRho_xx_le j y
  let s3 : ℝ := iteratedDeriv 3 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let s2 : ℝ := iteratedDeriv 2 Real.smoothTransition
    (8 * (4 : ℝ) ^ j * b1A2LowCutoffRho x y - (1 / 2 : ℝ))
  let Ax : ℝ := 8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x))
  let Ay : ℝ := 8 * (4 : ℝ) ^ j *
    (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y))
  let B : ℝ := 8 * (4 : ℝ) ^ j * (2 * Real.pi ^ 2 *
    (Real.cos (Real.pi * y) ^ 2 - Real.sin (Real.pi * y) ^ 2))
  have hs3 : |s3| ≤ C3 := hC3 _
  have hs2 : |s2| ≤ C2 := hC2 _
  have hAx' : |Ax| ≤ 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := hAx
  have hAy' : |Ay| ≤ 4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j := hAy
  have hB' : |B| ≤ 16 * Real.pi ^ 2 * (4 : ℝ) ^ j := hB
  rw [partialXYY_cutoff_formula]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  change |-(s3 * Ax * Ay ^ 2 + s2 * Ax * B)| ≤ _
  calc
    _ ≤ |s3 * Ax * Ay ^ 2| + |s2 * Ax * B| := by
      rw [abs_neg]
      exact abs_add_le _ _
    _ = |s3| * |Ax| * |Ay| ^ 2 + |s2| * |Ax| * |B| := by
      simp only [abs_mul, abs_pow]
    _ ≤ C3 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
          (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) ^ 2 +
        C2 * (4 * Real.sqrt 3 * Real.pi * (2 : ℝ) ^ j) *
          (16 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      gcongr
    _ = (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by
      have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs3' : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
        calc
          _ = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hs]
      rw [four_pow_eq_two_pow_sq]
      ring_nf
      rw [hs3']
      ring

lemma partialXYY_cutoff_sub_formula (j : ℕ) :
    partialX (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) = fun x y =>
      partialX (partialY (partialY (b1A2LowDyadicCutoff j))) x y -
        partialX (partialY (partialY (b1A2LowDyadicCutoff (j + 1)))) x y := by
  rw [partialYY_cutoff_sub_formula]
  exact partialX_sub_of_contDiff
    (contDiff_partialY (contDiff_partialY (contDiff_b1A2LowDyadicCutoff j)))
    (contDiff_partialY (contDiff_partialY (contDiff_b1A2LowDyadicCutoff (j + 1))))

lemma norm_partialXYY_cutoff_sub_le_of_mem_annulus {C2 C3 : ℝ}
    (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialX (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by
  rw [partialXYY_cutoff_sub_formula j]
  have hj := norm_partialXYY_cutoff_le_of_shell hC20 hC30 hC2 hC3 j hm.1
  have hnext : ‖partialX (partialY (partialY (b1A2LowDyadicCutoff (j + 1)))) x y‖ ≤
      8 * ((192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) := by
    by_cases hn : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
    · have h := norm_partialXYY_cutoff_le_of_shell hC20 hC30 hC2 hC3 (j + 1) hn
      rw [show (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j by rw [pow_succ]; ring] at h
      convert h using 1 <;> ring
    · have hzero := partialXYY_cutoff_eq_zero_of_outer (j + 1) (lt_of_not_ge hn)
      rw [hzero, norm_zero]
      positivity
  exact (norm_sub_le _ _).trans (by nlinarith)


lemma denominator_lower_of_mem_annulus {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} {x y : ℝ} (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y := by
  have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
    unfold b1A2LowCutoffRho
    positivity
  have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
    calc
      _ ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
        have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ _ := hm.1
  exact b1A2LocalDenominator_support_lower hμ hxc hyc hρ

/-- Convert any first angular estimate to the literal Euclidean shell radius. -/
lemma norm_first_le_radius {K : ℝ} {z : ℂ} {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j)
    (hL : (|x| + |y|) * ‖z‖ ≤ K) :
    ‖z‖ ≤ K / b1A2UncutRieszSingularRadius j := by
  obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus hxc hyc hm
  have hbpos := b1A2UncutRieszSingularRadius_pos j
  have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
    apply (Real.le_sqrt hbpos.le (by positivity)).2
    rw [b1A2UncutRieszSingularRadius_sq]
    exact hqlo
  have hs : Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  apply (le_div_iff₀ hbpos).2
  calc
    ‖z‖ * b1A2UncutRieszSingularRadius j ≤ (|x| + |y|) * ‖z‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.trans hs) (norm_nonneg _)
    _ ≤ K := hL

/-- Convert any quadratic angular estimate to the literal shell radius. -/
lemma norm_second_le_radius_sq {K : ℝ} {z : ℂ} {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j)
    (hL : (x ^ 2 + y ^ 2) * ‖z‖ ≤ K) :
    ‖z‖ ≤ K / (b1A2UncutRieszSingularRadius j) ^ 2 := by
  obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus hxc hyc hm
  have hbpos := b1A2UncutRieszSingularRadius_pos j
  have hb2 : (b1A2UncutRieszSingularRadius j) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rw [b1A2UncutRieszSingularRadius_sq]
    exact hqlo
  apply (le_div_iff₀ (pow_pos hbpos 2)).2
  calc
    ‖z‖ * (b1A2UncutRieszSingularRadius j) ^ 2 ≤
        ‖z‖ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
    _ = (x ^ 2 + y ^ 2) * ‖z‖ := mul_comm _ _
    _ ≤ K := hL

/-- The `Dyy * χx` summand. -/
def b1A2FirstCutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDyy μ x y) *
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

/-- The `4 * Dxy * χy` summand. -/
def b1A2SecondCutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  2 * (2 * b1A2LocalRieszDxy μ x y) *
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

/-- The `4 * Dy * χxy` summand. -/
def b1A2ThirdCutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  2 * (2 * b1A2LocalRieszDy μ x y) *
    partialX (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

/-- The `2 * Dx * χyy` summand. -/
def b1A2FourthCutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDx μ x y) *
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

/-- The `2 * R * χxyy` summand. -/
def b1A2FifthCutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) *
    partialX (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y

lemma norm_first_residual_le_of_mem_annulus {C1 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y‖ ≤
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hD := denominator_lower_of_mem_annulus hμ hxc hyc hm
  have hR := norm_second_le_radius_sq hxc hyc hm
    (quadratic_mul_norm_b1A2LocalRieszDyy_le_of_denominator hμ hD)
  have hδ := norm_partialX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus hC10 hC1 j hm
  unfold b1A2FirstCutoffCorrectionXYYDyadicResidual
  calc
    _ = 2 * ‖b1A2LocalRieszDyy μ x y‖ *
        ‖partialX (fun u v => b1A2LowDyadicCutoff j u v -
          b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
      simp only [norm_mul, norm_ofNat]
    _ ≤ 2 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
          (b1A2UncutRieszSingularRadius j) ^ 2) *
        (12 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j) := by
      gcongr
    _ = _ := by
      rw [b1A2UncutRieszSingularRadius_sq, four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

lemma norm_second_residual_le_of_mem_annulus {C1 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y‖ ≤
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hD := denominator_lower_of_mem_annulus hμ hxc hyc hm
  have hR := norm_second_le_radius_sq hxc hyc hm
    (quadratic_mul_norm_b1A2LocalRieszDxy_le_of_denominator hμ hD)
  have hδ := norm_partialY_cutoff_sub_le_of_mem_annulus hC10 hC1 j hm
  unfold b1A2SecondCutoffCorrectionXYYDyadicResidual
  calc
    _ = 4 * ‖b1A2LocalRieszDxy μ x y‖ *
        ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
          b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
      simp only [norm_mul, norm_ofNat]
      ring
    _ ≤ 4 * (3 * (2 * Real.pi) ^ 2 /
          (b1A2UncutRieszSingularRadius j) ^ 2) *
        (12 * Real.sqrt 3 * Real.pi * C1 * (2 : ℝ) ^ j) := by
      gcongr
    _ = _ := by
      rw [b1A2UncutRieszSingularRadius_sq, four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

lemma norm_third_residual_le_of_mem_annulus {C2 μ : ℝ}
    (hC20 : 0 ≤ C2) (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y‖ ≤
      7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 3 := by
  have hD := denominator_lower_of_mem_annulus hμ hxc hyc hm
  have hR := norm_first_le_radius hxc hyc hm
    (l1Radius_mul_norm_b1A2LocalRieszDy_le_of_denominator hμ hD)
  have hδ := norm_partialXY_cutoff_sub_le_of_mem_annulus hC20 hC2 j hm
  unfold b1A2ThirdCutoffCorrectionXYYDyadicResidual
  calc
    _ = 4 * ‖b1A2LocalRieszDy μ x y‖ *
        ‖partialX (partialY (fun u v => b1A2LowDyadicCutoff j u v -
          b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
      simp only [norm_mul, norm_ofNat]
      ring
    _ ≤ 4 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
        (5 * (48 * C2) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      have hbpos := b1A2UncutRieszSingularRadius_pos j
      gcongr
    _ = _ := by
      rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

lemma norm_fourth_residual_le_of_mem_annulus {C1 C2 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hxc : |x| ≤ (1 / 2 : ℝ)) (hyc : |y| ≤ (1 / 2 : ℝ))
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2FourthCutoffCorrectionXYYDyadicResidual μ j x y‖ ≤
      80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hD := denominator_lower_of_mem_annulus hμ hxc hyc hm
  have hR := norm_first_le_radius hxc hyc hm
    (l1Radius_mul_norm_b1A2LocalRieszDx_le_of_denominator hμ hD)
  have hδ := norm_partialYY_cutoff_sub_le_of_mem_annulus hC10 hC20 hC1 hC2 j hm
  unfold b1A2FourthCutoffCorrectionXYYDyadicResidual
  calc
    _ = 2 * ‖b1A2LocalRieszDx μ x y‖ *
        ‖partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
          b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
      simp only [norm_mul, norm_ofNat]
    _ ≤ 2 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
        (5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
      have hbpos := b1A2UncutRieszSingularRadius_pos j
      gcongr
    _ = _ := by
      rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

lemma norm_fifth_residual_le_of_mem_annulus {C2 C3 μ : ℝ}
    (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) {j : ℕ} {x y : ℝ}
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖b1A2FifthCutoffCorrectionXYYDyadicResidual μ j x y‖ ≤
      18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by
  have hR := norm_b1A2LocalRiesz_le_one hμ x y
  have hδ := norm_partialXYY_cutoff_sub_le_of_mem_annulus hC20 hC30 hC2 hC3 j hm
  unfold b1A2FifthCutoffCorrectionXYYDyadicResidual
  calc
    _ = 2 * ‖b1A2LocalRiesz μ x y‖ *
        ‖partialX (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
          b1A2LowDyadicCutoff (j + 1) u v))) x y‖ := by
      simp only [norm_mul, norm_ofNat]
    _ ≤ 2 * 1 * (9 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3) := by gcongr
    _ = _ := by ring


/-- The five new summands are exactly the pre-existing literal XYY cutoff
correction; no term has been reordered across a Riesz factor. -/
theorem b1A2CutoffCorrectionXYYDyadicResidual_eq_five
    (μ : ℝ) (j : ℕ) (x y : ℝ) :
    b1A2CutoffCorrectionXYYDyadicResidual μ j x y =
      b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y +
      b1A2FourthCutoffCorrectionXYYDyadicResidual μ j x y +
      b1A2FifthCutoffCorrectionXYYDyadicResidual μ j x y := by
  unfold b1A2CutoffCorrectionXYYDyadicResidual
    b1A2FirstCutoffCorrectionXYYDyadicResidual
    b1A2SecondCutoffCorrectionXYYDyadicResidual
    b1A2ThirdCutoffCorrectionXYYDyadicResidual
    b1A2FourthCutoffCorrectionXYYDyadicResidual
    b1A2FifthCutoffCorrectionXYYDyadicResidual
  ring

/-- Pointwise mass-uniform bound for the entire literal mixed XYY residual. -/
theorem norm_partialXYY_shell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖partialX (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) x y‖ ≤
      38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        ((2 : ℝ) ^ j) ^ 3 +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        ((2 : ℝ) ^ j) ^ 3 +
      7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 3 +
      80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 +
      18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hU := norm_two_mul_localThird_mul_dyadicCutoff_sub_le
      (D := b1A2LocalRieszDxyy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3) hμ (by positivity)
      (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxyy_le_of_denominator hμ
        (by positivity) hD) j hx hy
    have hU' : ‖b1A2UncutRieszXYYDyadicResidual μ j x y‖ ≤
        38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
      change ‖(2 * b1A2LocalRieszDxyy μ x y) *
        (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤ _
      convert hU using 1 <;> ring
    have h1 := norm_first_residual_le_of_mem_annulus hC10 hC1 hμ hxc hyc hm
    have h2 := norm_second_residual_le_of_mem_annulus hC10 hC1 hμ hxc hyc hm
    have h3 := norm_third_residual_le_of_mem_annulus hC20 hC2 hμ hxc hyc hm
    have h4 := norm_fourth_residual_le_of_mem_annulus hC10 hC20 hC1 hC2 hμ hxc hyc hm
    have h5 := norm_fifth_residual_le_of_mem_annulus hC20 hC30 hC2 hC3 hμ hm
    rw [b1A2LowModelZeroDyadicShell_third_XYY_eq_uncut_add_correction hμ j]
    change ‖b1A2UncutRieszXYYDyadicResidual μ j x y +
      b1A2CutoffCorrectionXYYDyadicResidual μ j x y‖ ≤ _
    rw [b1A2CutoffCorrectionXYYDyadicResidual_eq_five]
    have t0 := norm_add_le (b1A2UncutRieszXYYDyadicResidual μ j x y)
      (b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2FourthCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2FifthCutoffCorrectionXYYDyadicResidual μ j x y)
    have t1 := norm_add_le
      (b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2FourthCutoffCorrectionXYYDyadicResidual μ j x y)
      (b1A2FifthCutoffCorrectionXYYDyadicResidual μ j x y)
    have t2 := norm_add_le
      (b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y)
      (b1A2FourthCutoffCorrectionXYYDyadicResidual μ j x y)
    have t3 := norm_add_le
      (b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y +
       b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y)
      (b1A2ThirdCutoffCorrectionXYYDyadicResidual μ j x y)
    have t4 := norm_add_le (b1A2FirstCutoffCorrectionXYYDyadicResidual μ j x y)
      (b1A2SecondCutoffCorrectionXYYDyadicResidual μ j x y)
    linarith
  · rw [(b1A2LowModelZeroDyadicShell_third_support μ j hm).2.2.2, norm_zero]
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    positivity

/-- Full mass- and shell-uniform period-`L1` estimate for XYY. -/
theorem periodicL1Norm_partialXYY_shell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialX (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 38 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
    3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * ((2 : ℝ) ^ j) ^ 3 +
    9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * ((2 : ℝ) ^ j) ^ 3 +
    7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 3 +
    80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * ((2 : ℝ) ^ j) ^ 3 +
    18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j
  have h1 := contDiff_partialY hp.smooth
  have h2 := contDiff_partialY h1
  have hp1x := periodicX_partialY (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialY (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialY (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialY (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialX (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialX (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialX (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.2.2) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.2.2) hy hyc)
    (fun _ _ hx hy => norm_partialXYY_shell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring


/-- Full XYY shell after third oscillation, with its distinct `n₀ n₁²`
Fourier denominator. -/
theorem norm_periodicKernel2_partialXYY_shell_div_le {C1 C2 C3 μ R : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (partialX (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 2)‖ ≤
      (2432 * (2 * Real.pi) ^ 3 +
        480 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * C1 +
        1152 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * C1 +
        960 * C2 * (2 * Real.pi) ^ 2 +
        10 * (48 * C2 + 16 * C1) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * C3 + 64 * C2) * Real.sqrt 3) *
        (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialX (contDiff_partialY (contDiff_partialY
      (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous n).trans
    (periodicL1Norm_partialXYY_shell_le hC10 hC20 hC30 hC1 hC2 hC3 hμ j)
  rw [norm_div, norm_mul, norm_pow, norm_fourier_denominator, norm_fourier_denominator]
  calc
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * |(n 0 : ℝ)|) * (2 * Real.pi * |(n 1 : ℝ)|) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        7680 * C2 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        80 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 64 * C2) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * R) * (2 * Real.pi * R) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

/-- Specialization to the three already proved global transition majorants. -/
theorem periodicL1Norm_partialXYY_shell_le_proved {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialX (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      3840 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      9216 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      7680 * b1A2SmoothTransitionSecondDerivBound * Real.pi ^ 3 *
        (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      80 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j +
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        64 * b1A2SmoothTransitionSecondDerivBound) * Real.sqrt 3 * Real.pi ^ 3 *
        (2 : ℝ) ^ j := by
  exact periodicL1Norm_partialXYY_shell_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ j

/-- The normalized XYY estimate with no unproved transition-bound premise. -/
theorem norm_periodicKernel2_partialXYY_shell_div_le_proved {μ R : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (partialX (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 2)‖ ≤
      (2432 * (2 * Real.pi) ^ 3 +
        480 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
        1152 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
        960 * b1A2SmoothTransitionSecondDerivBound * (2 * Real.pi) ^ 2 +
        10 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
          64 * b1A2SmoothTransitionSecondDerivBound) * Real.sqrt 3) *
        (2 : ℝ) ^ j / R ^ 3 := by
  exact norm_periodicKernel2_partialXYY_shell_div_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ hR j n hn0 hn1 hscale0 hscale1

end
end SquareIce.MassiveMultiplier.XYY
