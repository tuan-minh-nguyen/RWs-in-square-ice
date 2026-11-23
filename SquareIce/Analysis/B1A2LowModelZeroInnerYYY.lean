import SquareIce.Analysis.B1A2LowModelZeroCutoffHigher
import SquareIce.Analysis.B1A2LowModelZeroInnerUncut
import SquareIce.Analysis.B1A2LowModelZeroMixedYXX

/-!
# Complete pure-inner third residual on a physical dyadic shell

The radial cutoff, not the scalar Riesz numerator, is symmetric under coordinate
exchange. We prove the swap identities used to transport the accepted pure-`x`
cutoff bounds, and combine them with the separately proved `Dy` and `Dyy`
angular estimates. No full residual swap law is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- The radial variable is symmetric, although the local Riesz numerator is not. -/
lemma b1A2LowCutoffRho_swap (x y : ℝ) :
    b1A2LowCutoffRho y x = b1A2LowCutoffRho x y := by
  unfold b1A2LowCutoffRho
  ring

lemma b1A2LowDyadicCutoff_swap (j : ℕ) (x y : ℝ) :
    b1A2LowDyadicCutoff j y x = b1A2LowDyadicCutoff j x y := by
  unfold b1A2LowDyadicCutoff b1A2LowDyadicCutoffReal b1A2LowDyadicHighCutoffReal
  rw [b1A2LowCutoffRho_swap]

lemma contDiff_b1A2LowDyadicCutoffSub (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) :=
  (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))

/-- Differentiation in the second coordinate after a swap is differentiation
in the first coordinate before it. -/
lemma partialY_swap {f : ℝ → ℝ → ℂ}
    (hf : Differentiable ℝ (Function.uncurry f)) (x y : ℝ) :
    partialY (fun u v => f v u) x y = partialX f y x := by
  have hs : Differentiable ℝ (Function.uncurry (fun u v => f v u)) := by
    exact hf.comp (differentiable_snd.prodMk differentiable_fst)
  rw [partialY_eq_deriv hs, partialX_eq_deriv hf]

lemma mem_b1A2LowModelZeroDyadicAnnulus_swap {j : ℕ} {x y : ℝ}
    (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    (y, x) ∈ b1A2LowModelZeroDyadicAnnulus j := by
  rcases hm with ⟨ho, hi⟩
  constructor
  · rw [b1A2LowCutoffRho_swap]
    exact ho
  · rw [b1A2LowCutoffRho_swap]
    exact hi

/-- The literal cutoff difference is symmetric. -/
lemma b1A2LowDyadicCutoffSub_swap (j : ℕ) (x y : ℝ) :
    (b1A2LowDyadicCutoff j y x - b1A2LowDyadicCutoff (j + 1) y x) =
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) := by
  exact congrArg₂ (· - ·) (b1A2LowDyadicCutoff_swap j x y)
    (b1A2LowDyadicCutoff_swap (j + 1) x y)

lemma partialY_b1A2LowDyadicCutoff_sub_eq_partialX_swap (j : ℕ) (x y : ℝ) :
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y =
    partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) y x := by
  let χ : ℝ → ℝ → ℂ := fun u v =>
    b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v
  have hχ : Differentiable ℝ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoffSub j).differentiable (by simp)
  have hs : (fun u v => χ v u) = χ := by
    funext u v
    exact b1A2LowDyadicCutoffSub_swap j u v
  change partialY χ x y = partialX χ y x
  exact (congrArg (fun m : ℝ → ℝ → ℂ => partialY m x y) hs).symm.trans
    (partialY_swap hχ x y)

lemma partialYY_b1A2LowDyadicCutoff_sub_eq_partialXX_swap (j : ℕ) (x y : ℝ) :
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y =
    partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) y x := by
  let χ : ℝ → ℝ → ℂ := fun u v =>
    b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v
  have h1 : partialY χ = fun u v => partialX χ v u := by
    funext u v
    exact partialY_b1A2LowDyadicCutoff_sub_eq_partialX_swap j u v
  change partialY (partialY χ) x y = partialX (partialX χ) y x
  rw [h1]
  exact partialY_swap ((contDiff_partialX (contDiff_b1A2LowDyadicCutoffSub j)).differentiable
    (by simp)) x y

lemma partialYYY_b1A2LowDyadicCutoff_sub_eq_partialXXX_swap (j : ℕ) (x y : ℝ) :
    partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y =
    partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) y x := by
  let χ : ℝ → ℝ → ℂ := fun u v =>
    b1A2LowDyadicCutoff j u v - b1A2LowDyadicCutoff (j + 1) u v
  have h2 : partialY (partialY χ) = fun u v => partialX (partialX χ) v u := by
    funext u v
    exact partialYY_b1A2LowDyadicCutoff_sub_eq_partialXX_swap j u v
  change partialY (partialY (partialY χ)) x y = partialX (partialX (partialX χ)) y x
  rw [h2]
  exact partialY_swap ((contDiff_partialX (contDiff_partialX
    (contDiff_b1A2LowDyadicCutoffSub j))).differentiable (by simp)) x y

lemma partialY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y = 0 := by
  rw [partialY_b1A2LowDyadicCutoff_sub_eq_partialX_swap]
  exact partialX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
    (fun hm => hx (mem_b1A2LowModelZeroDyadicAnnulus_swap hm))

lemma partialYY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y = 0 := by
  rw [partialYY_b1A2LowDyadicCutoff_sub_eq_partialXX_swap]
  exact partialXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
    (fun hm => hx (mem_b1A2LowModelZeroDyadicAnnulus_swap hm))

lemma partialYYY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y = 0 := by
  rw [partialYYY_b1A2LowDyadicCutoff_sub_eq_partialXXX_swap]
  exact partialXXX_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j
    (fun hm => hx (mem_b1A2LowModelZeroDyadicAnnulus_swap hm))


lemma norm_partialYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y‖ ≤
      5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j := by
  rw [partialYY_b1A2LowDyadicCutoff_sub_eq_partialXX_swap]
  exact norm_partialXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    hC10 hC20 hC1 hC2 j (mem_b1A2LowModelZeroDyadicAnnulus_swap hm)

lemma norm_partialYYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus {C1 C2 C3 : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (j : ℕ) {x y : ℝ} (hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j) :
    ‖partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y‖ ≤
      9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  rw [partialYYY_b1A2LowDyadicCutoff_sub_eq_partialXXX_swap]
  exact norm_partialXXX_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
    hC10 hC20 hC30 hC1 hC2 hC3 j (mem_b1A2LowModelZeroDyadicAnnulus_swap hm)

/-- The three literal pure-inner cutoff-derivative summands. -/
def b1A2FirstCutoffCorrectionYYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDyy μ x y) *
    partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v) x y

def b1A2SecondCutoffCorrectionYYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDy μ x y) *
    partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v)) x y

def b1A2ThirdCutoffCorrectionYYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRiesz μ x y) *
    partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
      b1A2LowDyadicCutoff (j + 1) u v))) x y

lemma b1A2FirstCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y = 0 := by
  rw [b1A2FirstCutoffCorrectionYYYDyadicResidual,
    partialY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma b1A2SecondCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y = 0 := by
  rw [b1A2SecondCutoffCorrectionYYYDyadicResidual,
    partialYY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

lemma b1A2ThirdCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ} (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y = 0 := by
  rw [b1A2ThirdCutoffCorrectionYYYDyadicResidual,
    partialYYY_b1A2LowDyadicCutoff_sub_eq_zero_of_not_mem_annulus j hx, mul_zero]

/-- Pointwise control of the first pure-inner cutoff correction. -/
theorem norm_b1A2FirstCutoffCorrectionYYYDyadicResidual_le {C μ : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y‖ ≤
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by unfold b1A2LowCutoffRho; positivity
    have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
      calc
        b1A2LowCutoffRho x y ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
          have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        _ ≤ (3 / 16 : ℝ) := hm.1
    have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
    have hquad := quadratic_mul_norm_b1A2LocalRieszDyy_le_of_denominator hμ hD
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
      hxc hyc hm
    have hb2 : (b1A2UncutRieszSingularRadius j) ^ 2 ≤ x ^ 2 + y ^ 2 := by
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hr : ‖b1A2LocalRieszDyy μ x y‖ ≤
        (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 / (b1A2UncutRieszSingularRadius j) ^ 2 := by
      apply (le_div_iff₀ (pow_pos hbpos 2)).2
      calc
        ‖b1A2LocalRieszDyy μ x y‖ * (b1A2UncutRieszSingularRadius j) ^ 2 ≤
            ‖b1A2LocalRieszDyy μ x y‖ * (x ^ 2 + y ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (norm_nonneg _)
        _ = (x ^ 2 + y ^ 2) * ‖b1A2LocalRieszDyy μ x y‖ := mul_comm _ _
        _ ≤ (5 / 2 : ℝ) * (2 * Real.pi) ^ 2 := hquad
    have hδ := norm_partialY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus hC0 hC j hm
    unfold b1A2FirstCutoffCorrectionYYYDyadicResidual
    calc
      _ = 6 * ‖b1A2LocalRieszDyy μ x y‖ *
          ‖partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v) x y‖ := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 6 * ((5 / 2 : ℝ) * (2 * Real.pi) ^ 2 /
            (b1A2UncutRieszSingularRadius j) ^ 2) *
          (12 * Real.sqrt 3 * Real.pi * C * (2 : ℝ) ^ j) := by gcongr
      _ = 11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C *
          (4 : ℝ) ^ j * (2 : ℝ) ^ j := by
        rw [b1A2UncutRieszSingularRadius_sq]
        have hq : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        field_simp [Real.pi_ne_zero, hq]
        ring
  · rw [b1A2FirstCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity

-- The shared YXX angular and cutoff-difference bounds are imported above.

/-- Pointwise control of the second pure-inner cutoff correction. -/
theorem norm_b1A2SecondCutoffCorrectionYYYDyadicResidual_le {C1 C2 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y‖ ≤
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hR := norm_b1A2LocalRieszDy_le_of_mem_annulus hμ hxc hyc hm
    have hδ := norm_partialYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC1 hC2 j hm
    unfold b1A2SecondCutoffCorrectionYYYDyadicResidual
    calc
      _ = 6 * ‖b1A2LocalRieszDy μ x y‖ *
          ‖partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v)) x y‖ := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 6 * ((2 * Real.pi) ^ 2 / b1A2UncutRieszSingularRadius j) *
          (5 * (48 * C2 + 16 * C1) * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
        have hbpos := b1A2UncutRieszSingularRadius_pos j
        gcongr
      _ = 240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
          ((2 : ℝ) ^ j) ^ 3 := by
        rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
        have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        field_simp [Real.pi_ne_zero, hq]
        ring
  · rw [b1A2SecondCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity

/-- Pointwise control of the third pure-inner cutoff correction. -/
theorem norm_b1A2ThirdCutoffCorrectionYYYDyadicResidual_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y‖ ≤
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hR := norm_b1A2LocalRiesz_le_one hμ x y
    have hδ := norm_partialYYY_b1A2LowDyadicCutoff_sub_le_of_mem_annulus
      hC10 hC20 hC30 hC1 hC2 hC3 j hm
    unfold b1A2ThirdCutoffCorrectionYYYDyadicResidual
    calc
      _ = 2 * ‖b1A2LocalRiesz μ x y‖ *
          ‖partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
            b1A2LowDyadicCutoff (j + 1) u v))) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * 1 * (9 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 *
          Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3) := by gcongr
      _ = _ := by ring
  · rw [b1A2ThirdCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    positivity

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

lemma contDiff_b1A2LocalRieszDy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
  rw [← partialY_b1A2LocalRiesz hμ]
  exact contDiff_partialY (contDiff_b1A2LocalRiesz hμ)

lemma contDiff_b1A2LocalRieszDyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
  rw [← partialY_b1A2LocalRieszDy hμ]
  exact contDiff_partialY (contDiff_b1A2LocalRieszDy hμ)

lemma periodic_x_b1A2LocalRieszDy {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDy μ x y) 1 := by
  rw [← partialY_b1A2LocalRiesz hμ]
  exact periodicX_partialY ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))
    (periodic_x_b1A2LocalRiesz μ) y

lemma periodic_y_b1A2LocalRieszDy {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDy μ x) 1 := by
  rw [← partialY_b1A2LocalRiesz hμ]
  exact periodicY_partialY ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))
    (periodic_y_b1A2LocalRiesz μ) x

lemma periodic_x_b1A2LocalRieszDyy {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDyy μ x y) 1 := by
  rw [← partialY_b1A2LocalRieszDy hμ]
  exact periodicX_partialY ((contDiff_b1A2LocalRieszDy hμ).differentiable (by simp))
    (periodic_x_b1A2LocalRieszDy hμ) y

lemma periodic_y_b1A2LocalRieszDyy {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDyy μ x) 1 := by
  rw [← partialY_b1A2LocalRieszDy hμ]
  exact periodicY_partialY ((contDiff_b1A2LocalRieszDy hμ).differentiable (by simp))
    (periodic_y_b1A2LocalRieszDy hμ) x

lemma smoothPeriodicLow_b1A2FirstCutoffCorrectionYYYDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x) 1) := by
  have hχ := contDiff_b1A2LowDyadicCutoffSub j
  have hp0x (z : ℝ) : Function.Periodic (fun u =>
      b1A2LowDyadicCutoff j u z - b1A2LowDyadicCutoff (j + 1) u z) 1 :=
    periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)
  have hp0y (z : ℝ) : Function.Periodic (fun v =>
      b1A2LowDyadicCutoff j z v - b1A2LowDyadicCutoff (j + 1) z v) 1 :=
    periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)
  have hp1x := periodicX_partialY (hχ.differentiable (by simp)) hp0x
  have hp1y := periodicY_partialY (hχ.differentiable (by simp)) hp0y
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_x_b1A2LocalRieszDyy hμ y))).mul (hp1x y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_y_b1A2LocalRieszDyy hμ x))).mul (hp1y x)

lemma contDiff_b1A2FirstCutoffCorrectionYYYDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) : ContDiff ℝ ∞ (Function.uncurry
      (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j)) := by
  exact (contDiff_const.mul (contDiff_const.mul
    (contDiff_b1A2LocalRieszDyy hμ))).mul
      (contDiff_partialY (contDiff_b1A2LowDyadicCutoffSub j))

lemma smoothPeriodicLow_b1A2SecondCutoffCorrectionYYYDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x) 1) := by
  have hχ := contDiff_b1A2LowDyadicCutoffSub j
  have hχ1 := contDiff_partialY hχ
  have hp0x (z : ℝ) : Function.Periodic (fun u =>
      b1A2LowDyadicCutoff j u z - b1A2LowDyadicCutoff (j + 1) u z) 1 :=
    periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)
  have hp0y (z : ℝ) : Function.Periodic (fun v =>
      b1A2LowDyadicCutoff j z v - b1A2LowDyadicCutoff (j + 1) z v) 1 :=
    periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)
  have hp1x := periodicX_partialY (hχ.differentiable (by simp)) hp0x
  have hp1y := periodicY_partialY (hχ.differentiable (by simp)) hp0y
  have hp2x := periodicX_partialY (hχ1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialY (hχ1.differentiable (by simp)) hp1y
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_x_b1A2LocalRieszDy hμ y))).mul (hp2x y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 3) (periodicLow_mul
      (periodicLow_const 2) (periodic_y_b1A2LocalRieszDy hμ x))).mul (hp2y x)

lemma contDiff_b1A2SecondCutoffCorrectionYYYDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) : ContDiff ℝ ∞ (Function.uncurry
      (b1A2SecondCutoffCorrectionYYYDyadicResidual μ j)) := by
  exact (contDiff_const.mul (contDiff_const.mul
    (contDiff_b1A2LocalRieszDy hμ))).mul
      (contDiff_partialY (contDiff_partialY (contDiff_b1A2LowDyadicCutoffSub j)))

lemma smoothPeriodicLow_b1A2ThirdCutoffCorrectionYYYDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic
      (b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x) 1) := by
  have hχ := contDiff_b1A2LowDyadicCutoffSub j
  have hχ1 := contDiff_partialY hχ
  have hχ2 := contDiff_partialY hχ1
  have hp0x (z : ℝ) : Function.Periodic (fun u =>
      b1A2LowDyadicCutoff j u z - b1A2LowDyadicCutoff (j + 1) u z) 1 :=
    periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j z)
      (periodic_x_b1A2LowDyadicCutoff (j + 1) z)
  have hp0y (z : ℝ) : Function.Periodic (fun v =>
      b1A2LowDyadicCutoff j z v - b1A2LowDyadicCutoff (j + 1) z v) 1 :=
    periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j z)
      (periodic_y_b1A2LowDyadicCutoff (j + 1) z)
  have hp1x := periodicX_partialY (hχ.differentiable (by simp)) hp0x
  have hp1y := periodicY_partialY (hχ.differentiable (by simp)) hp0y
  have hp2x := periodicX_partialY (hχ1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialY (hχ1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialY (hχ2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialY (hχ2.differentiable (by simp)) hp2y
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_x_b1A2LocalRiesz μ y)).mul (hp3x y)
  · intro x
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_y_b1A2LocalRiesz μ x)).mul (hp3y x)

lemma contDiff_b1A2ThirdCutoffCorrectionYYYDyadicResidual {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) : ContDiff ℝ ∞ (Function.uncurry
      (b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j)) := by
  exact (contDiff_const.mul (contDiff_b1A2LocalRiesz hμ)).mul
    (contDiff_partialY (contDiff_partialY (contDiff_partialY
      (contDiff_b1A2LowDyadicCutoffSub j))))

/-- The selected summands are exactly the existing pure-inner correction. -/
theorem b1A2CutoffCorrectionYYYDyadicResidual_eq_first_second_third
    (μ : ℝ) (j : ℕ) (x y : ℝ) :
    b1A2CutoffCorrectionYYYDyadicResidual μ j x y =
      b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y := by
  unfold b1A2CutoffCorrectionYYYDyadicResidual
    b1A2FirstCutoffCorrectionYYYDyadicResidual
    b1A2SecondCutoffCorrectionYYYDyadicResidual
    b1A2ThirdCutoffCorrectionYYYDyadicResidual
  ring

/-- Mass- and shell-uniform `L1` bound for the first pure-inner correction. -/
theorem periodicL1Norm_b1A2FirstCutoffCorrectionYYYDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j) ≤
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j := by
  let C : ℝ := 11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
    b1A2SmoothTransitionDerivBound * (4 : ℝ) ^ j * (2 : ℝ) ^ j
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2FirstCutoffCorrectionYYYDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2FirstCutoffCorrectionYYYDyadicResidual μ j) hp.1 hp.2
    (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => b1A2FirstCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => b1A2FirstCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hy hyc)
    (fun _ _ hx hy => norm_b1A2FirstCutoffCorrectionYYYDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring

/-- Mass- and shell-uniform `L1` bound for the second pure-inner correction. -/
theorem periodicL1Norm_b1A2SecondCutoffCorrectionYYYDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2SecondCutoffCorrectionYYYDyadicResidual μ j) ≤
      240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j := by
  let C : ℝ := 240 * (48 * b1A2SmoothTransitionSecondDerivBound +
    16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
      ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2SecondCutoffCorrectionYYYDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2SecondCutoffCorrectionYYYDyadicResidual μ j) hp.1 hp.2
    (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => b1A2SecondCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => b1A2SecondCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hy hyc)
    (fun _ _ hx hy => norm_b1A2SecondCutoffCorrectionYYYDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
      abs_deriv_b1A2SmoothTransition_le abs_iteratedDeriv_two_smoothTransition_le hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring

/-- Mass- and shell-uniform `L1` bound for the third pure-inner correction. -/
theorem periodicL1Norm_b1A2ThirdCutoffCorrectionYYYDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j) ≤
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 18 * (192 * b1A2SmoothTransitionThirdDerivBound +
    192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
      Real.sqrt 3 * Real.pi ^ 3 * ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2ThirdCutoffCorrectionYYYDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j) hp.1 hp.2
    (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => b1A2ThirdCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => b1A2ThirdCutoffCorrectionYYYDyadicResidual_eq_zero_of_not_mem_annulus μ j hz)
      hy hyc)
    (fun _ _ hx hy => norm_b1A2ThirdCutoffCorrectionYYYDyadicResidual_le
      b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
      b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
      abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
      hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq]
      ring

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- Pointwise uncut pure-inner numerator control from its cubic angular bound. -/
theorem norm_b1A2UncutRieszYYYDyadicResidual_le {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2UncutRieszYYYDyadicResidual μ j x y‖ ≤
      52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
  have h := norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDyyy) (C := 13 * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} hq1 hD => cubic_mul_norm_b1A2LocalRieszDyyy_le_of_denominator hμ
      (by positivity) hq1 hD) j hx hy
  change ‖(2 * b1A2LocalRieszDyyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤ _
  convert h using 1 <;> ring

/-- Pointwise control of the complete literal pure-inner third residual. -/
theorem norm_partialYYY_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j) (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) x y‖ ≤
      52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
        (4 : ℝ) ^ j * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        ((2 : ℝ) ^ j) ^ 3 +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
        ((2 : ℝ) ^ j) ^ 3 := by
  have hU := norm_b1A2UncutRieszYYYDyadicResidual_le hμ j hx hy
  have hF := norm_b1A2FirstCutoffCorrectionYYYDyadicResidual_le hC10 hC1 hμ j hx hy
  have hS := norm_b1A2SecondCutoffCorrectionYYYDyadicResidual_le
    hC10 hC20 hC1 hC2 hμ j hx hy
  have hT := norm_b1A2ThirdCutoffCorrectionYYYDyadicResidual_le
    hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy
  rw [b1A2LowModelZeroDyadicShell_third_inner_eq_uncut_add_correction hμ j]
  change ‖b1A2UncutRieszYYYDyadicResidual μ j x y +
    b1A2CutoffCorrectionYYYDyadicResidual μ j x y‖ ≤ _
  rw [b1A2CutoffCorrectionYYYDyadicResidual_eq_first_second_third]
  have h0 := norm_add_le (b1A2UncutRieszYYYDyadicResidual μ j x y)
    (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y +
      b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y)
  have h1 := norm_add_le
    (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y +
      b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y)
    (b1A2ThirdCutoffCorrectionYYYDyadicResidual μ j x y)
  have h2 := norm_add_le (b1A2FirstCutoffCorrectionYYYDyadicResidual μ j x y)
    (b1A2SecondCutoffCorrectionYYYDyadicResidual μ j x y)
  linarith

/-- **Full pure-inner third-residual `L1` estimate.** Every summand is the
literal one from the product rule, and every constant is explicit. -/
theorem periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_le {C1 C2 C3 μ : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
      240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
      18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 +
    11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 *
      (4 : ℝ) ^ j * (2 : ℝ) ^ j +
    240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
      ((2 : ℝ) ^ j) ^ 3 +
    18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 *
      ((2 : ℝ) ^ j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hp := smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j
  have h1 := contDiff_partialY hp.smooth
  have h2 := contDiff_partialY h1
  have hp1x := periodicX_partialY (hp.smooth.differentiable (by simp)) hp.periodic_x
  have hp1y := periodicY_partialY (hp.smooth.differentiable (by simp)) hp.periodic_y
  have hp2x := periodicX_partialY (h1.differentiable (by simp)) hp1x
  have hp2y := periodicY_partialY (h1.differentiable (by simp)) hp1y
  have hp3x := periodicX_partialY (h2.differentiable (by simp)) hp2x
  have hp3y := periodicY_partialY (h2.differentiable (by simp)) hp2y
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))))
    hp3x hp3y (b1A2LowCoreAreaRadius_pos j).le (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => eq_zero_of_radius_le_x_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.1) hx hxc)
    (fun _ _ hy hyc => eq_zero_of_radius_le_y_of_zero_off_annulus _ j
      (fun hz => (b1A2LowModelZeroDyadicShell_third_support μ j hz).2.1) hy hyc)
    (fun _ _ hx hy => norm_partialYYY_b1A2LowModelZeroDyadicShell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j hx hy)
  calc
    _ ≤ 4 * C * r ^ 2 := h
    _ = _ := by
      dsimp [C, r, b1A2LowCoreAreaRadius, b1A2UncutRieszSingularRadius]
      rw [four_pow_eq_two_pow_sq]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- **Full pure-inner shell after third oscillation.** -/
theorem norm_periodicKernel2_partialYYY_b1A2LowModelZeroDyadicShell_div_le
    {C1 C2 C3 μ R : ℝ}
    (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) (hC30 : 0 ≤ C3)
    (hC1 : ∀ t, |deriv Real.smoothTransition t| ≤ C1)
    (hC2 : ∀ t, |iteratedDeriv 2 Real.smoothTransition t| ≤ C2)
    (hC3 : ∀ t, |iteratedDeriv 3 Real.smoothTransition t| ≤ C3)
    (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3‖ ≤
      (3328 * (2 * Real.pi) ^ 3 +
        1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * C1 +
        30 * (48 * C2 + 16 * C1) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3) *
        (2 : ℝ) ^ j / R ^ 3 := by
  have hnum := (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_partialY (contDiff_partialY (contDiff_partialY
      (smoothPeriodicLow_b1A2LowModelZeroDyadicShell hμ j).smooth))).continuous n).trans
    (periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_le
      hC10 hC20 hC30 hC1 hC2 hC3 hμ j)
  rw [norm_div, norm_pow, norm_fourier_denominator]
  calc
    _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
        11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * C1 * (2 : ℝ) ^ j +
        240 * (48 * C2 + 16 * C1) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 * (2 : ℝ) ^ j +
        18 * (192 * C3 + 192 * C2 + 16 * C1) * Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

/-- Specialization of the full inner estimate to the proved global compactness
majorants. The only remaining parameter is the positive mass. -/
theorem periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_le_proved
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j +
      11520 * Real.sqrt 3 * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        b1A2SmoothTransitionDerivBound * (2 : ℝ) ^ j +
      240 * (48 * b1A2SmoothTransitionSecondDerivBound +
        16 * b1A2SmoothTransitionDerivBound) * Real.pi ^ 3 * (2 * Real.pi) ^ 2 *
        (2 : ℝ) ^ j +
      18 * (192 * b1A2SmoothTransitionThirdDerivBound +
        192 * b1A2SmoothTransitionSecondDerivBound + 16 * b1A2SmoothTransitionDerivBound) *
        Real.sqrt 3 * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  exact periodicL1Norm_partialYYY_b1A2LowModelZeroDyadicShell_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ j

/-- Normalized full inner shell with the proved transition majorants. -/
theorem norm_periodicKernel2_partialYYY_b1A2LowModelZeroDyadicShell_div_le_proved
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (partialY (partialY (partialY
      (b1A2LowModelZeroDyadicShell μ j)))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3‖ ≤
      (3328 * (2 * Real.pi) ^ 3 +
        1440 * Real.sqrt 3 * (2 * Real.pi) ^ 2 * b1A2SmoothTransitionDerivBound +
        30 * (48 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * (2 * Real.pi) ^ 2 +
        (9 / 4 : ℝ) * (192 * b1A2SmoothTransitionThirdDerivBound +
          192 * b1A2SmoothTransitionSecondDerivBound +
          16 * b1A2SmoothTransitionDerivBound) * Real.sqrt 3) *
        (2 : ℝ) ^ j / R ^ 3 := by
  exact norm_periodicKernel2_partialYYY_b1A2LowModelZeroDyadicShell_div_le
    b1A2SmoothTransitionDerivBound_nonneg b1A2SmoothTransitionSecondDerivBound_nonneg
    b1A2SmoothTransitionThirdDerivBound_nonneg abs_deriv_b1A2SmoothTransition_le
    abs_iteratedDeriv_two_smoothTransition_le abs_iteratedDeriv_three_smoothTransition_le
    hμ hR j n hn hscale

end
end SquareIce.MassiveMultiplier
