import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroUncutRiesz

/-!
# Inner and mixed uncut third residuals on physical dyadic shells

This file treats the summands in which all three derivatives fall on the
literal local Riesz factor and the dyadic cutoff difference is undifferentiated.
It proves a shared annular `L1` estimate from a cubic denominator weight, then
instantiates the actual pure-`y` channel.  No full-product supremum is used.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- A third-derivative factor times the undifferentiated cutoff difference has
exact annular support, independently of the particular third derivative. -/
lemma two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_not_mem_annulus
    (D : ℝ → ℝ → ℝ → ℂ) (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    rw [b1A2LowDyadicCutoff_sub_eq_zero_of_inner j hi, mul_zero]
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y := lt_of_not_ge ho
    rw [b1A2LowDyadicCutoff_sub_eq_zero_of_outer j ho', mul_zero]

/-- Centered-square support in the first coordinate. -/
lemma two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_radius_le_x
    (D : ℝ → ℝ → ℝ → ℂ) {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |x|) (hx : |x| ≤ 1 / 2) :
    (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr) (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2LowDyadicCutoff, hj, hj1]

/-- Centered-square support in the second coordinate. -/
lemma two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_radius_le_y
    (D : ℝ → ℝ → ℝ → ℂ) {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |y|) (hy : |y| ≤ 1 / 2) :
    (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y) = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr) (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2LowDyadicCutoff, hj, hj1]

/-- The cubic weight upgrades to a pointwise annular bound.  The constant `C`
is the numerator in `sqrt(x^2+y^2)^3 * ‖D‖ ≤ C`. -/
theorem norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    {D : ℝ → ℝ → ℝ → ℂ} {μ C : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hcubic : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 →
      4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y →
      (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖D μ x y‖ ≤ C)
    (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j)
    (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖(2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ ≤
      4 * C / (b1A2UncutRieszSingularRadius j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) := hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) := hy.trans (b1A2LowCoreAreaRadius_le_half j)
    have hρ0 : 0 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      positivity
    have hρ : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ) := by
      calc
        b1A2LowCutoffRho x y ≤ (4 : ℝ) ^ j * b1A2LowCutoffRho x y := by
          have hone : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        _ ≤ (3 / 16 : ℝ) := hm.1
    have hD := b1A2LocalDenominator_support_lower hμ hxc hyc hρ
    have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs x]
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs y]
    have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus hxc hyc hm
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
      apply (Real.le_sqrt hbpos.le (by positivity)).2
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hb3 : (b1A2UncutRieszSingularRadius j) ^ 3 ≤
        (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 := pow_le_pow_left₀ hbpos.le hb 3
    have hqpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := hbpos.trans_le hb
    have hn : ‖D μ x y‖ ≤ C / (b1A2UncutRieszSingularRadius j) ^ 3 := by
      calc
        ‖D μ x y‖ ≤ C / (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 := by
          apply (le_div_iff₀ (pow_pos hqpos 3)).2
          simpa only [mul_comm] using hcubic hq1 hD
        _ ≤ C / (b1A2UncutRieszSingularRadius j) ^ 3 :=
          div_le_div_of_nonneg_left hC (pow_pos hbpos 3) hb3
    have hΔ : ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ ≤ 2 := by
      calc
        _ ≤ ‖b1A2LowDyadicCutoff j x y‖ + ‖b1A2LowDyadicCutoff (j + 1) x y‖ :=
          norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_b1A2LowDyadicCutoff_le_one j x y)
          (norm_b1A2LowDyadicCutoff_le_one (j + 1) x y)
        _ = 2 := by norm_num
    calc
      ‖(2 * D μ x y) *
          (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ =
          2 * ‖D μ x y‖ *
            ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * ‖D μ x y‖ * 2 := by gcongr
      _ = 4 * ‖D μ x y‖ := by ring
      _ ≤ 4 * (C / (b1A2UncutRieszSingularRadius j) ^ 3) := by gcongr
      _ = 4 * C / (b1A2UncutRieszSingularRadius j) ^ 3 := by ring
  · rw [two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_not_mem_annulus D μ j hm,
      norm_zero]
    exact div_nonneg (by positivity) (pow_pos (b1A2UncutRieszSingularRadius_pos j) 3).le

/-- Shared mass-free period-`L1` estimate for an uncut third channel. -/
theorem periodicL1Norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    {D : ℝ → ℝ → ℝ → ℂ} {μ C : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hcubic : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 →
      4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y →
      (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖D μ x y‖ ≤ C)
    (hperx : ∀ y, Function.Periodic (fun x => D μ x y) 1)
    (hpery : ∀ x, Function.Periodic (D μ x) 1) (j : ℕ) :
    periodicL1Norm (fun x y => (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) ≤
      2048 * C * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  let m : ℝ → ℝ → ℂ := fun x y => (2 * D μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)
  let C' : ℝ := 4 * C / (b1A2UncutRieszSingularRadius j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hmx : ∀ y, Function.Periodic (fun x => m x y) 1 := by
    intro y
    exact (periodicLow_mul (periodicLow_const 2) (hperx y)).mul
      (periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j y)
        (periodic_x_b1A2LowDyadicCutoff (j + 1) y))
  have hmy : ∀ x, Function.Periodic (m x) 1 := by
    intro x
    exact (periodicLow_mul (periodicLow_const 2) (hpery x)).mul
      (periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j x)
        (periodic_y_b1A2LowDyadicCutoff (j + 1) x))
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := m) hmx hmy (b1A2LowCoreAreaRadius_pos j).le
    (b1A2LowCoreAreaRadius_le_half j)
    (fun _ _ hx hxc => two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_radius_le_x D hx hxc)
    (fun _ _ hy hyc => two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_radius_le_y D hy hyc)
    (fun _ _ hx hy => norm_two_mul_localThird_mul_dyadicCutoff_sub_le hμ hC hcubic j hx hy)
  change periodicL1Norm m ≤ _
  calc
    periodicL1Norm m ≤ 4 * C' * r ^ 2 := h
    _ = 2048 * C * Real.pi ^ 3 * (2 : ℝ) ^ j := by
      dsimp [C', r, b1A2UncutRieszSingularRadius, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- Smoothness of an uncut third channel. -/
lemma contDiff_two_mul_localThird_mul_dyadicCutoff_sub
    {D : ℝ → ℝ → ℝ → ℂ} {μ : ℝ} (j : ℕ)
    (hD : ContDiff ℝ ∞ (Function.uncurry (D μ))) :
    ContDiff ℝ ∞ (Function.uncurry (fun x y => (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y))) :=
  (contDiff_const.mul hD).mul
    ((contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1)))

/-- Every Fourier coefficient of an uncut third channel has the period-`L1`
majorant. -/
theorem norm_periodicKernel2_two_mul_localThird_mul_dyadicCutoff_sub_le
    {D : ℝ → ℝ → ℝ → ℂ} {μ C : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hcubic : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 ≤ 1 →
      4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y →
      (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖D μ x y‖ ≤ C)
    (hperx : ∀ y, Function.Periodic (fun x => D μ x y) 1)
    (hpery : ∀ x, Function.Periodic (D μ x) 1)
    (hD : ContDiff ℝ ∞ (Function.uncurry (D μ))) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (fun x y => (2 * D μ x y) *
      (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) n‖ ≤
      2048 * C * Real.pi ^ 3 * (2 : ℝ) ^ j := by
  exact (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_two_mul_localThird_mul_dyadicCutoff_sub j hD).continuous n).trans
      (periodicL1Norm_two_mul_localThird_mul_dyadicCutoff_sub_le
        hμ hC hcubic hperx hpery j)

/-- The literal pure-inner uncut third-derivative summand. -/
def b1A2UncutRieszYYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDyyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

/-- All remaining pure-inner Leibniz summands. -/
def b1A2CutoffCorrectionYYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDyy μ x y) *
      partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    3 * (2 * b1A2LocalRieszDy μ x y) *
      partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRiesz μ x y) *
      partialY (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y

/-- Smoothness of the literal pure-inner third local-Riesz partial. -/
lemma contDiff_b1A2LocalRieszDyyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyyy μ)) := by
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.1]
  exact contDiff_partialY (contDiff_partialY (contDiff_partialY
    (contDiff_b1A2LocalRiesz hμ)))

/-- Outer-coordinate periodicity of the pure-inner third partial. -/
lemma periodic_x_b1A2LocalRieszDyyy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDyyy μ x z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hx0 : ∀ y, Function.Periodic (fun x => b1A2LocalRiesz μ x y) 1 :=
    periodic_x_b1A2LocalRiesz μ
  have hx1 : ∀ y, Function.Periodic (fun x => partialY (b1A2LocalRiesz μ) x y) 1 :=
    fun y => periodicX_partialY (hR.differentiable (by simp)) hx0 y
  have hx2 : ∀ y, Function.Periodic
      (fun x => partialY (partialY (b1A2LocalRiesz μ)) x y) 1 :=
    fun y => periodicX_partialY ((contDiff_partialY hR).differentiable (by simp)) hx1 y
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.1]
  exact periodicX_partialY
    ((contDiff_partialY (contDiff_partialY hR)).differentiable (by simp)) hx2 z

/-- Inner-coordinate periodicity of the pure-inner third partial. -/
lemma periodic_y_b1A2LocalRieszDyyy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (b1A2LocalRieszDyyy μ z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hdata := periodicMixedThird_of_contDiff hR
    (periodic_x_b1A2LocalRiesz μ) (periodic_y_b1A2LocalRiesz μ)
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.1]
  exact periodicY_partialY
    ((contDiff_partialY (contDiff_partialY hR)).differentiable (by simp))
    hdata.periodic_y_my2 z

/-- Exact zero-off-annulus law for the literal pure-inner uncut summand. -/
theorem b1A2UncutRieszYYYDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszYYYDyadicResidual μ j x y = 0 :=
  two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_not_mem_annulus
    b1A2LocalRieszDyyy μ j hx

/-- **Mass- and shell-uniform pure-inner uncut numerator.** -/
theorem periodicL1Norm_b1A2UncutRieszYYYDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszYYYDyadicResidual μ j) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := periodicL1Norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDyyy) (C := 13 * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} hq1 hD => cubic_mul_norm_b1A2LocalRieszDyyy_le_of_denominator hμ
      (by positivity) hq1 hD)
    (periodic_x_b1A2LocalRieszDyyy hμ) (periodic_y_b1A2LocalRieszDyyy hμ) j
  change periodicL1Norm (fun x y => (2 * b1A2LocalRieszDyyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) ≤ _
  convert h using 1
  ring

/-- Every Fourier coefficient of the literal pure-inner uncut numerator. -/
theorem norm_periodicKernel2_b1A2UncutRieszYYYDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszYYYDyadicResidual μ j) n‖ ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := norm_periodicKernel2_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDyyy) (C := 13 * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} hq1 hD => cubic_mul_norm_b1A2LocalRieszDyyy_le_of_denominator hμ
      (by positivity) hq1 hD)
    (periodic_x_b1A2LocalRieszDyyy hμ) (periodic_y_b1A2LocalRieszDyyy hμ)
    (contDiff_b1A2LocalRieszDyyy hμ) j n
  change ‖periodicKernel2 (fun x y => (2 * b1A2LocalRieszDyyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) n‖ ≤ _
  convert h using 1
  ring

/-- The full pure-inner third residual is the uncut-Riesz term and the explicit
cutoff correction, with the literal shell and no synonymous product. -/
theorem b1A2LowModelZeroDyadicShell_third_inner_eq_uncut_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) =
      fun x y => b1A2UncutRieszYYYDyadicResidual μ j x y +
        b1A2CutoffCorrectionYYYDyadicResidual μ j x y := by
  have hR0 := contDiff_b1A2LocalRiesz hμ
  have hDy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact contDiff_partialY hR0
  have hDyy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ]
    exact contDiff_partialY hDy0
  have hR : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y)) := contDiff_const.mul hR0
  have hDy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDy μ x y)) := contDiff_const.mul hDy0
  have hDyy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDyy μ x y)) := contDiff_const.mul hDyy0
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hR1 : partialY (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDy μ x y := by
    rw [Product.partialY_two hR0, partialY_b1A2LocalRiesz hμ]
  have hR2 : partialY (partialY (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDyy μ x y := by
    rw [hR1, Product.partialY_two hDy0, partialY_b1A2LocalRieszDy hμ]
  have hR3 : partialY (partialY (partialY
      (fun x y => 2 * b1A2LocalRiesz μ x y))) =
      fun x y => 2 * b1A2LocalRieszDyyy μ x y := by
    rw [hR2, Product.partialY_two hDyy0, partialY_b1A2LocalRieszDyy hμ]
  have hprod := Product.partialYYY_mul hR hχ
  change partialY (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) =
    fun x y =>
      partialY (partialY (partialY (fun u v => 2 * b1A2LocalRiesz μ u v))) x y * χ x y +
        3 * partialY (partialY (fun u v => 2 * b1A2LocalRiesz μ u v)) x y * partialY χ x y +
        3 * partialY (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialY (partialY χ) x y +
        (2 * b1A2LocalRiesz μ x y) * partialY (partialY (partialY χ)) x y at hprod
  rw [hR3, hR2, hR1] at hprod
  rw [hprod]
  funext x y
  simp only [b1A2UncutRieszYYYDyadicResidual, b1A2CutoffCorrectionYYYDyadicResidual]
  dsimp [χ]
  ring

/-- Pure-inner uncut numerical shell contribution after third oscillation. -/
theorem norm_periodicKernel2_b1A2UncutRieszYYYDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 1 ≠ 0) (hscale : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2UncutRieszYYYDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3‖ ≤
      3328 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
  rw [norm_div, norm_pow, norm_fourier_denominator]
  have hnum := norm_periodicKernel2_b1A2UncutRieszYYYDyadicResidual_le hμ j n
  calc
    ‖periodicKernel2 (b1A2UncutRieszYYYDyadicResidual μ j) n‖ /
        (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 ≤
        (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * |(n 1 : ℝ)|) ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * R) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = 3328 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin

/-- Literal uncut summand for two outer derivatives and one inner derivative. -/
def b1A2UncutRieszYXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxxy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

/-- Literal uncut summand for one outer derivative and two inner derivatives. -/
def b1A2UncutRieszXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

lemma contDiff_b1A2LocalRieszDxxy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxxy μ)) := by
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.1]
  exact contDiff_partialY (contDiff_partialX (contDiff_partialX
    (contDiff_b1A2LocalRiesz hμ)))

lemma contDiff_b1A2LocalRieszDxyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxyy μ)) := by
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.2]
  exact contDiff_partialX (contDiff_partialY (contDiff_partialY
    (contDiff_b1A2LocalRiesz hμ)))

lemma periodic_x_b1A2LocalRieszDxxy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDxxy μ x z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have h0 : ∀ y, Function.Periodic (fun x => b1A2LocalRiesz μ x y) 1 :=
    periodic_x_b1A2LocalRiesz μ
  have h1 : ∀ y, Function.Periodic (fun x => partialX (b1A2LocalRiesz μ) x y) 1 :=
    fun y => periodicX_partialX (hR.differentiable (by simp)) h0 y
  have h2 : ∀ y, Function.Periodic
      (fun x => partialX (partialX (b1A2LocalRiesz μ)) x y) 1 :=
    fun y => periodicX_partialX ((contDiff_partialX hR).differentiable (by simp)) h1 y
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.1]
  exact periodicX_partialY
    ((contDiff_partialX (contDiff_partialX hR)).differentiable (by simp)) h2 z

lemma periodic_y_b1A2LocalRieszDxxy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (b1A2LocalRieszDxxy μ z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have h0 : ∀ x, Function.Periodic (b1A2LocalRiesz μ x) 1 :=
    periodic_y_b1A2LocalRiesz μ
  have h1 : ∀ x, Function.Periodic (partialX (b1A2LocalRiesz μ) x) 1 :=
    fun x => periodicY_partialX (hR.differentiable (by simp)) h0 x
  have h2 : ∀ x, Function.Periodic (partialX (partialX (b1A2LocalRiesz μ)) x) 1 :=
    fun x => periodicY_partialX ((contDiff_partialX hR).differentiable (by simp)) h1 x
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.1]
  exact periodicY_partialY
    ((contDiff_partialX (contDiff_partialX hR)).differentiable (by simp)) h2 z

lemma periodic_x_b1A2LocalRieszDxyy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDxyy μ x z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have h0 : ∀ y, Function.Periodic (fun x => b1A2LocalRiesz μ x y) 1 :=
    periodic_x_b1A2LocalRiesz μ
  have h1 : ∀ y, Function.Periodic (fun x => partialY (b1A2LocalRiesz μ) x y) 1 :=
    fun y => periodicX_partialY (hR.differentiable (by simp)) h0 y
  have h2 : ∀ y, Function.Periodic
      (fun x => partialY (partialY (b1A2LocalRiesz μ)) x y) 1 :=
    fun y => periodicX_partialY ((contDiff_partialY hR).differentiable (by simp)) h1 y
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.2]
  exact periodicX_partialX
    ((contDiff_partialY (contDiff_partialY hR)).differentiable (by simp)) h2 z

lemma periodic_y_b1A2LocalRieszDxyy {μ : ℝ} (hμ : 0 < μ) (z : ℝ) :
    Function.Periodic (b1A2LocalRieszDxyy μ z) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have h0 : ∀ x, Function.Periodic (b1A2LocalRiesz μ x) 1 :=
    periodic_y_b1A2LocalRiesz μ
  have h1 : ∀ x, Function.Periodic (partialY (b1A2LocalRiesz μ) x) 1 :=
    fun x => periodicY_partialY (hR.differentiable (by simp)) h0 x
  have h2 : ∀ x, Function.Periodic (partialY (partialY (b1A2LocalRiesz μ)) x) 1 :=
    fun x => periodicY_partialY ((contDiff_partialY hR).differentiable (by simp)) h1 x
  rw [← (b1A2LocalRiesz_third_derivatives hμ).2.2.2]
  exact periodicY_partialX
    ((contDiff_partialY (contDiff_partialY hR)).differentiable (by simp)) h2 z

/-- Exact zero-off-annulus law for the mixed `YXX` uncut summand. -/
theorem b1A2UncutRieszYXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszYXXDyadicResidual μ j x y = 0 :=
  two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_not_mem_annulus
    b1A2LocalRieszDxxy μ j hx

/-- Exact zero-off-annulus law for the mixed `XYY` uncut summand. -/
theorem b1A2UncutRieszXYYDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszXYYDyadicResidual μ j x y = 0 :=
  two_mul_localThird_mul_dyadicCutoff_sub_eq_zero_of_not_mem_annulus
    b1A2LocalRieszDxyy μ j hx

/-- Mass-free `L1` estimate for the literal mixed `YXX` uncut numerator. -/
theorem periodicL1Norm_b1A2UncutRieszYXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszYXXDyadicResidual μ j) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := periodicL1Norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDxxy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxxy_le_of_denominator hμ
      (by positivity) hD)
    (periodic_x_b1A2LocalRieszDxxy hμ) (periodic_y_b1A2LocalRieszDxxy hμ) j
  change periodicL1Norm (fun x y => (2 * b1A2LocalRieszDxxy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) ≤ _
  convert h using 1
  ring

/-- Every Fourier coefficient of the literal mixed `YXX` uncut numerator. -/
theorem norm_periodicKernel2_b1A2UncutRieszYXXDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszYXXDyadicResidual μ j) n‖ ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := norm_periodicKernel2_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDxxy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxxy_le_of_denominator hμ
      (by positivity) hD)
    (periodic_x_b1A2LocalRieszDxxy hμ) (periodic_y_b1A2LocalRieszDxxy hμ)
    (contDiff_b1A2LocalRieszDxxy hμ) j n
  change ‖periodicKernel2 (fun x y => (2 * b1A2LocalRieszDxxy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) n‖ ≤ _
  convert h using 1
  ring

/-- Mass-free `L1` estimate for the literal mixed `XYY` uncut numerator. -/
theorem periodicL1Norm_b1A2UncutRieszXYYDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszXYYDyadicResidual μ j) ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := periodicL1Norm_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDxyy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxyy_le_of_denominator hμ
      (by positivity) hD)
    (periodic_x_b1A2LocalRieszDxyy hμ) (periodic_y_b1A2LocalRieszDxyy hμ) j
  change periodicL1Norm (fun x y => (2 * b1A2LocalRieszDxyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) ≤ _
  convert h using 1
  ring

/-- Every Fourier coefficient of the literal mixed `XYY` uncut numerator. -/
theorem norm_periodicKernel2_b1A2UncutRieszXYYDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszXYYDyadicResidual μ j) n‖ ≤
      19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  have h := norm_periodicKernel2_two_mul_localThird_mul_dyadicCutoff_sub_le
    (D := b1A2LocalRieszDxyy) (C := (19 / 2 : ℝ) * (2 * Real.pi) ^ 3) hμ (by positivity)
    (fun {_x _y} _hq1 hD => cubic_mul_norm_b1A2LocalRieszDxyy_le_of_denominator hμ
      (by positivity) hD)
    (periodic_x_b1A2LocalRieszDxyy hμ) (periodic_y_b1A2LocalRieszDxyy hμ)
    (contDiff_b1A2LocalRieszDxyy hμ) j n
  change ‖periodicKernel2 (fun x y => (2 * b1A2LocalRieszDxyy μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)) n‖ ≤ _
  convert h using 1
  ring

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin

/-- Every remaining `YXX` Leibniz summand, with its axes kept literal. -/
def b1A2CutoffCorrectionYXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxx μ x y) *
      partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    2 * (2 * b1A2LocalRieszDxy μ x y) *
      partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    2 * (2 * b1A2LocalRieszDx μ x y) *
      partialY (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRieszDy μ x y) *
      partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRiesz μ x y) *
      partialY (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y

/-- Every remaining `XYY` Leibniz summand, with its axes kept literal. -/
def b1A2CutoffCorrectionXYYDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDyy μ x y) *
      partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    2 * (2 * b1A2LocalRieszDxy μ x y) *
      partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    2 * (2 * b1A2LocalRieszDy μ x y) *
      partialX (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRieszDx μ x y) *
      partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRiesz μ x y) *
      partialX (partialY (partialY (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y

/-- Exact product rule for the literal mixed `YXX` shell residual. -/
theorem b1A2LowModelZeroDyadicShell_third_YXX_eq_uncut_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialY (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) =
      fun x y => b1A2UncutRieszYXXDyadicResidual μ j x y +
        b1A2CutoffCorrectionYXXDyadicResidual μ j x y := by
  have hR0 := contDiff_b1A2LocalRiesz hμ
  have hDx0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR0
  have hDy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact contDiff_partialY hR0
  have hDxx0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx0
  have hDxy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxy μ)) := by
    rw [← partialY_b1A2LocalRieszDx hμ]
    exact contDiff_partialY hDx0
  have hR : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y)) := contDiff_const.mul hR0
  have hDx : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDx μ x y)) := contDiff_const.mul hDx0
  have hDxx : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDxx μ x y)) := contDiff_const.mul hDxx0
  have hDxy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDxy μ x y)) := contDiff_const.mul hDxy0
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hRx : partialX (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDx μ x y := by
    rw [Product.partialX_two hR0, partialX_b1A2LocalRiesz hμ]
  have hRxx : partialX (partialX (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDxx μ x y := by
    rw [hRx, Product.partialX_two hDx0, partialX_b1A2LocalRieszDx hμ]
  have hRxy : partialY (partialX (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDxy μ x y := by
    rw [hRx, Product.partialY_two hDx0, partialY_b1A2LocalRieszDx hμ]
  have hRy : partialY (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDy μ x y := by
    rw [Product.partialY_two hR0, partialY_b1A2LocalRiesz hμ]
  have hRxxy : partialY (partialX (partialX
      (fun x y => 2 * b1A2LocalRiesz μ x y))) =
      fun x y => 2 * b1A2LocalRieszDxxy μ x y := by
    rw [hRxx, Product.partialY_two hDxx0, partialY_b1A2LocalRieszDxx hμ]
  have hprod := Product.partialYXX_mul hR hχ
  change partialY (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) =
    fun x y =>
      partialY (partialX (partialX (fun u v => 2 * b1A2LocalRiesz μ u v))) x y * χ x y +
        partialX (partialX (fun u v => 2 * b1A2LocalRiesz μ u v)) x y * partialY χ x y +
        2 * partialY (partialX (fun u v => 2 * b1A2LocalRiesz μ u v)) x y * partialX χ x y +
        2 * partialX (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialY (partialX χ) x y +
        partialY (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialX (partialX χ) x y +
        (2 * b1A2LocalRiesz μ x y) * partialY (partialX (partialX χ)) x y at hprod
  rw [hRxxy, hRxx, hRxy, hRx, hRy] at hprod
  rw [hprod]
  funext x y
  simp only [b1A2UncutRieszYXXDyadicResidual, b1A2CutoffCorrectionYXXDyadicResidual]
  dsimp [χ]
  ring

/-- Exact product rule for the literal mixed `XYY` shell residual. -/
theorem b1A2LowModelZeroDyadicShell_third_XYY_eq_uncut_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialX (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) =
      fun x y => b1A2UncutRieszXYYDyadicResidual μ j x y +
        b1A2CutoffCorrectionXYYDyadicResidual μ j x y := by
  have hR0 := contDiff_b1A2LocalRiesz hμ
  have hDx0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR0
  have hDy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact contDiff_partialY hR0
  have hDyy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ]
    exact contDiff_partialY hDy0
  have hDxy0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxy μ)) := by
    rw [← partialY_b1A2LocalRieszDx hμ]
    exact contDiff_partialY hDx0
  have hR : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y)) := contDiff_const.mul hR0
  have hDy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDy μ x y)) := contDiff_const.mul hDy0
  have hDyy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDyy μ x y)) := contDiff_const.mul hDyy0
  have hDxy : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDxy μ x y)) := contDiff_const.mul hDxy0
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hRy : partialY (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDy μ x y := by
    rw [Product.partialY_two hR0, partialY_b1A2LocalRiesz hμ]
  have hRyy : partialY (partialY (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDyy μ x y := by
    rw [hRy, Product.partialY_two hDy0, partialY_b1A2LocalRieszDy hμ]
  have hRyx : partialX (partialY (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDxy μ x y := by
    rw [hRy, Product.partialX_two hDy0, partialX_b1A2LocalRieszDy_cell hμ]
  have hRx : partialX (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDx μ x y := by
    rw [Product.partialX_two hR0, partialX_b1A2LocalRiesz hμ]
  have hRxyy : partialX (partialY (partialY
      (fun x y => 2 * b1A2LocalRiesz μ x y))) =
      fun x y => 2 * b1A2LocalRieszDxyy μ x y := by
    rw [hRyy, Product.partialX_two hDyy0, partialX_b1A2LocalRieszDyy hμ]
  have hprod := Product.partialXYY_mul hR hχ
  change partialX (partialY (partialY (b1A2LowModelZeroDyadicShell μ j))) =
    fun x y =>
      partialX (partialY (partialY (fun u v => 2 * b1A2LocalRiesz μ u v))) x y * χ x y +
        partialY (partialY (fun u v => 2 * b1A2LocalRiesz μ u v)) x y * partialX χ x y +
        2 * partialX (partialY (fun u v => 2 * b1A2LocalRiesz μ u v)) x y * partialY χ x y +
        2 * partialY (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialX (partialY χ) x y +
        partialX (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialY (partialY χ) x y +
        (2 * b1A2LocalRiesz μ x y) * partialX (partialY (partialY χ)) x y at hprod
  rw [hRxyy, hRyy, hRyx, hRy, hRx] at hprod
  rw [hprod]
  funext x y
  simp only [b1A2UncutRieszXYYDyadicResidual, b1A2CutoffCorrectionXYYDyadicResidual]
  dsimp [χ]
  ring

/-- `YXX` uncut numerator with its actual reciprocal denominator `(n₀²n₁)⁻¹`. -/
theorem norm_periodicKernel2_b1A2UncutRieszYXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2UncutRieszYXXDyadicResidual μ j) n /
        ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 2 *
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)))‖ ≤
      2432 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
  rw [norm_div, norm_mul, norm_pow, norm_fourier_denominator, norm_fourier_denominator]
  have hnum := norm_periodicKernel2_b1A2UncutRieszYXXDyadicResidual_le hμ j n
  calc
    ‖periodicKernel2 (b1A2UncutRieszYXXDyadicResidual μ j) n‖ /
        ((2 * Real.pi * |(n 0 : ℝ)|) ^ 2 * (2 * Real.pi * |(n 1 : ℝ)|)) ≤
        (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * |(n 0 : ℝ)|) ^ 2 * (2 * Real.pi * |(n 1 : ℝ)|)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * R) ^ 2 * (2 * Real.pi * R)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = 2432 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

/-- `XYY` uncut numerator with its actual reciprocal denominator `(n₀n₁²)⁻¹`. -/
theorem norm_periodicKernel2_b1A2UncutRieszXYYDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0)
    (hscale0 : R ≤ |(n 0 : ℝ)|) (hscale1 : R ≤ |(n 1 : ℝ)|) :
    ‖periodicKernel2 (b1A2UncutRieszXYYDyadicResidual μ j) n /
        ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 2)‖ ≤
      2432 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
  rw [norm_div, norm_mul, norm_pow, norm_fourier_denominator, norm_fourier_denominator]
  have hnum := norm_periodicKernel2_b1A2UncutRieszXYYDyadicResidual_le hμ j n
  calc
    ‖periodicKernel2 (b1A2UncutRieszXYYDyadicResidual μ j) n‖ /
        ((2 * Real.pi * |(n 0 : ℝ)|) * (2 * Real.pi * |(n 1 : ℝ)|) ^ 2) ≤
        (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * |(n 0 : ℝ)|) * (2 * Real.pi * |(n 1 : ℝ)|) ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (19456 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          ((2 * Real.pi * R) * (2 * Real.pi * R) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = 2432 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
      field_simp [Real.pi_ne_zero, hR.ne']
      ring

end
end SquareIce.MassiveMultiplier
