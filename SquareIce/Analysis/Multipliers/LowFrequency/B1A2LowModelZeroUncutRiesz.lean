import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroDyadicL1
import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroCoreArea

/-!
# Uncut local-Riesz third residuals on physical dyadic shells

The only Riesz factor differentiated in `b1A2UncutRieszXXXDyadicResidual` is
the literal, untruncated local Riesz symbol.  The cutoff difference is
undifferentiated.  We prove an annular support law and a mass- and
shell-uniform period `L1` estimate for this numerical contribution.

This is one summand in the Leibniz expansion of the full third residual.  The
cutoff-derivative correction is deliberately not claimed here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- The third-outer-derivative summand in which every derivative falls on the
unweighted local Riesz factor and none falls on the dyadic cutoff. -/
def b1A2UncutRieszXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  (2 * b1A2LocalRieszDxxx μ x y) *
    (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)

/-- Every remaining pure-outer Leibniz summand.  At least one derivative falls
on the cutoff difference in each term, so no term here is silently included
in the untruncated-Riesz estimate. -/
def b1A2CutoffCorrectionXXXDyadicResidual (μ : ℝ) (j : ℕ) (x y : ℝ) : ℂ :=
  3 * (2 * b1A2LocalRieszDxx μ x y) *
      partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v) x y +
    3 * (2 * b1A2LocalRieszDx μ x y) *
      partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v)) x y +
    (2 * b1A2LocalRiesz μ x y) *
      partialX (partialX (partialX (fun u v => b1A2LowDyadicCutoff j u v -
        b1A2LowDyadicCutoff (j + 1) u v))) x y

/-- The zero Fourier coefficient of the pointwise norm is exactly the period
`L1` norm, including its real/ complex coercion. -/
lemma periodicKernel2_norm_zero_eq_periodicL1Norm (m : ℝ → ℝ → ℂ) :
    periodicKernel2 (fun x y => (‖m x y‖ : ℂ)) (fun _ => 0) =
      (periodicL1Norm m : ℂ) := by
  rw [periodicKernel2_eq_iterated]
  unfold periodicL1Norm
  simp only [periodicPhase, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x _
  exact intervalIntegral.integral_ofReal

/-- A pointwise bound on a centered square gives the corresponding period
`L1` bound.  This is the `L1` form of the existing centered-support area
lemma; the nonnegative integrand needs no separate measurability hypothesis. -/
theorem periodicL1Norm_le_four_mul_of_centered_support
    {m : ℝ → ℝ → ℂ}
    (hmx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hmy : ∀ x, Function.Periodic (m x) 1) {C r : ℝ}
    (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2)
    (hm0x : ∀ x y, r ≤ |x| → |x| ≤ 1 / 2 → m x y = 0)
    (hm0y : ∀ x y, r ≤ |y| → |y| ≤ 1 / 2 → m x y = 0)
    (hmC : ∀ x y, |x| ≤ r → |y| ≤ r → ‖m x y‖ ≤ C) :
    periodicL1Norm m ≤ 4 * C * r ^ 2 := by
  have h := norm_periodicKernel2_le_four_mul_of_centered_support
    (m := fun x y => (‖m x y‖ : ℂ))
    (fun y x => by
      change (‖m (x + 1) y‖ : ℂ) = (‖m x y‖ : ℂ)
      rw [show m (x + 1) y = m x y from hmx y x])
    (fun x y => by
      change (‖m x (y + 1)‖ : ℂ) = (‖m x y‖ : ℂ)
      rw [show m x (y + 1) = m x y from hmy x y]) hr hrhalf
    (fun x y hx hxc => by rw [hm0x x y hx hxc, norm_zero, Complex.ofReal_zero])
    (fun x y hy hyc => by rw [hm0y x y hy hyc, norm_zero, Complex.ofReal_zero])
    (fun x y hx hy => by simpa using hmC x y hx hy) (fun _ => 0)
  rw [periodicKernel2_norm_zero_eq_periodicL1Norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (periodicL1Norm_nonneg m)] at h
  exact h

/-- The cutoff difference vanishes beyond the outer edge of shell `j`. -/
lemma b1A2LowDyadicCutoff_sub_eq_zero_of_outer (j : ℕ) {x y : ℝ}
    (h : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y) :
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y = 0 := by
  have hj : b1A2LowDyadicCutoff j x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero h.le]
    simp
  have hnext : (3 / 16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      positivity
    rw [pow_succ]
    nlinarith
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 0 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_zero hnext]
    simp
  rw [hj, hj1, sub_self]

/-- The cutoff difference vanishes inside the inner edge of shell `j`. -/
lemma b1A2LowDyadicCutoff_sub_eq_zero_of_inner (j : ℕ) {x y : ℝ}
    (h : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y = 0 := by
  have hj1 : b1A2LowDyadicCutoff (j + 1) x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one h.le]
    simp
  have hj : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ) := by
    have hρ : 0 ≤ b1A2LowCutoffRho x y := by
      unfold b1A2LowCutoffRho
      positivity
    calc
      (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤
          (4 : ℝ) ^ j * (4 * b1A2LowCutoffRho x y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y := by rw [pow_succ]; ring
      _ ≤ (1 / 16 : ℝ) := h.le
  have hj0 : b1A2LowDyadicCutoff j x y = 1 := by
    rw [b1A2LowDyadicCutoff, b1A2LowDyadicCutoffReal_eq_one hj]
    simp
  rw [hj0, hj1, sub_self]

/-- Exact annular support of the undifferentiated-cutoff residual. -/
theorem b1A2UncutRieszXXXDyadicResidual_eq_zero_of_not_mem_annulus
    (μ : ℝ) (j : ℕ) {x y : ℝ}
    (hx : (x, y) ∉ b1A2LowModelZeroDyadicAnnulus j) :
    b1A2UncutRieszXXXDyadicResidual μ j x y = 0 := by
  by_cases ho : (4 : ℝ) ^ j * b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)
  · have hi : (4 : ℝ) ^ (j + 1) * b1A2LowCutoffRho x y < (1 / 16 : ℝ) :=
      lt_of_not_ge (fun hi => hx ⟨ho, hi⟩)
    rw [b1A2UncutRieszXXXDyadicResidual,
      b1A2LowDyadicCutoff_sub_eq_zero_of_inner j hi, mul_zero]
  · have ho' : (3 / 16 : ℝ) < (4 : ℝ) ^ j * b1A2LowCutoffRho x y :=
      lt_of_not_ge ho
    rw [b1A2UncutRieszXXXDyadicResidual,
      b1A2LowDyadicCutoff_sub_eq_zero_of_outer j ho', mul_zero]

/-- Derivative periodicity is inherited by the literal third local-Riesz
partial; no smooth approximation replaces it. -/
lemma periodic_x_b1A2LocalRieszDxxx {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszDxxx μ x y) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hDxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx
  have hxDx : ∀ z, Function.Periodic (fun x => b1A2LocalRieszDx μ x z) 1 := by
    intro z
    rw [← partialX_b1A2LocalRiesz hμ]
    exact periodicX_partialX (hR.differentiable (by simp))
      (periodic_x_b1A2LocalRiesz μ) z
  rw [← partialX_b1A2LocalRieszDxx hμ]
  apply periodicX_partialX (hDxx.differentiable (by simp))
  intro z
  rw [← partialX_b1A2LocalRieszDx hμ]
  exact periodicX_partialX (hDx.differentiable (by simp)) hxDx z

/-- Inner-coordinate periodicity of the same third partial. -/
lemma periodic_y_b1A2LocalRieszDxxx {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszDxxx μ x) 1 := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hDxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx
  have hyDx : ∀ z, Function.Periodic (b1A2LocalRieszDx μ z) 1 := by
    intro z
    rw [← partialX_b1A2LocalRiesz hμ]
    exact periodicY_partialX (hR.differentiable (by simp))
      (periodic_y_b1A2LocalRiesz μ) z
  rw [← partialX_b1A2LocalRieszDxx hμ]
  apply periodicY_partialX (hDxx.differentiable (by simp))
  intro z
  rw [← partialX_b1A2LocalRieszDx hμ]
  exact periodicY_partialX (hDx.differentiable (by simp)) hyDx z

/-- The uncut residual is genuinely one-periodic in both coordinates. -/
lemma smoothPeriodicLow_b1A2UncutRieszXXXDyadicResidual_periodic
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    (∀ y, Function.Periodic
      (fun x => b1A2UncutRieszXXXDyadicResidual μ j x y) 1) ∧
    (∀ x, Function.Periodic (b1A2UncutRieszXXXDyadicResidual μ j x) 1) := by
  constructor
  · intro y
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_x_b1A2LocalRieszDxxx hμ y)).mul
      (periodicLow_sub (periodic_x_b1A2LowDyadicCutoff j y)
        (periodic_x_b1A2LowDyadicCutoff (j + 1) y))
  · intro x
    exact (periodicLow_mul (periodicLow_const 2)
      (periodic_y_b1A2LocalRieszDxxx hμ x)).mul
      (periodicLow_sub (periodic_y_b1A2LowDyadicCutoff j x)
        (periodic_y_b1A2LowDyadicCutoff (j + 1) x))

/-- The lower radial scale on the `j`-th physical annulus, in the Euclidean
rather than sine-squared metric. -/
def b1A2UncutRieszSingularRadius (j : ℕ) : ℝ :=
  1 / (8 * Real.pi * (2 : ℝ) ^ j)

lemma b1A2UncutRieszSingularRadius_pos (j : ℕ) :
    0 < b1A2UncutRieszSingularRadius j := by
  unfold b1A2UncutRieszSingularRadius
  positivity

lemma four_pow_eq_two_pow_sq (j : ℕ) :
    (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
  calc
    (4 : ℝ) ^ j = (2 ^ 2 : ℝ) ^ j := by norm_num
    _ = (2 : ℝ) ^ (2 * j) := (pow_mul 2 2 j).symm
    _ = (2 : ℝ) ^ (j * 2) := by rw [Nat.mul_comm]
    _ = ((2 : ℝ) ^ j) ^ 2 := by rw [pow_mul]

lemma b1A2UncutRieszSingularRadius_sq (j : ℕ) :
    (b1A2UncutRieszSingularRadius j) ^ 2 =
      1 / (64 * Real.pi ^ 2 * (4 : ℝ) ^ j) := by
  rw [b1A2UncutRieszSingularRadius, four_pow_eq_two_pow_sq]
  have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  field_simp [Real.pi_ne_zero, hq]
  ring

lemma b1A2LowCoreAreaRadius_succ_le (j : ℕ) :
    b1A2LowCoreAreaRadius (j + 1) ≤ b1A2LowCoreAreaRadius j := by
  unfold b1A2LowCoreAreaRadius
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  rw [pow_succ]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

/-- The literal uncut residual vanishes outside the first support-square
coordinate. -/
lemma b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_x
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |x|) (hx : |x| ≤ 1 / 2) :
    b1A2UncutRieszXXXDyadicResidual μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero hx hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2UncutRieszXXXDyadicResidual, b1A2LowDyadicCutoff, hj, hj1]

/-- The second support-square coordinate is identical. -/
lemma b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_y
    {μ : ℝ} {j : ℕ} {x y : ℝ}
    (hr : b1A2LowCoreAreaRadius j ≤ |y|) (hy : |y| ≤ 1 / 2) :
    b1A2UncutRieszXXXDyadicResidual μ j x y = 0 := by
  have hj : b1A2LowDyadicCutoffReal j x y = 0 := by
    by_contra hn
    exact (not_lt_of_ge hr)
      (abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn)
  have hj1 : b1A2LowDyadicCutoffReal (j + 1) x y = 0 := by
    by_contra hn
    have hlt := abs_lt_b1A2LowCoreAreaRadius_of_dyadicCutoff_ne_zero_y hy hn
    exact (not_lt_of_ge (hr.trans' (b1A2LowCoreAreaRadius_succ_le j))) hlt
  simp [b1A2UncutRieszXXXDyadicResidual, b1A2LowDyadicCutoff, hj, hj1]

/-- Mass-uniform pointwise control on the support square.  Away from the
physical annulus the residual is exactly zero; on the annulus the cubic
local-Riesz estimate and the lower radial scale give the stated explicit
constant. -/
theorem norm_b1A2UncutRieszXXXDyadicResidual_le {μ : ℝ} (hμ : 0 < μ)
    (j : ℕ) {x y : ℝ}
    (hx : |x| ≤ b1A2LowCoreAreaRadius j)
    (hy : |y| ≤ b1A2LowCoreAreaRadius j) :
    ‖b1A2UncutRieszXXXDyadicResidual μ j x y‖ ≤
      52 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
  by_cases hm : (x, y) ∈ b1A2LowModelZeroDyadicAnnulus j
  · have hxc : |x| ≤ (1 / 2 : ℝ) :=
      hx.trans (b1A2LowCoreAreaRadius_le_half j)
    have hyc : |y| ≤ (1 / 2 : ℝ) :=
      hy.trans (b1A2LowCoreAreaRadius_le_half j)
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
    have hq : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs x]
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
      have hprod : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith [sq_abs y]
    have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    have hcubic := cubic_mul_norm_b1A2LocalRieszDxxx_le_of_denominator
      hμ hq hq1 hD
    obtain ⟨hqlo, _⟩ := quadratic_bounds_of_mem_b1A2LowModelZeroDyadicAnnulus
      hxc hyc hm
    have hbpos := b1A2UncutRieszSingularRadius_pos j
    have hb : b1A2UncutRieszSingularRadius j ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
      apply (Real.le_sqrt hbpos.le hq).2
      rw [b1A2UncutRieszSingularRadius_sq]
      exact hqlo
    have hb3 : (b1A2UncutRieszSingularRadius j) ^ 3 ≤
        (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 :=
      pow_le_pow_left₀ hbpos.le hb 3
    have hqpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := hbpos.trans_le hb
    have hn : ‖b1A2LocalRieszDxxx μ x y‖ ≤
        13 * (2 * Real.pi) ^ 3 / (b1A2UncutRieszSingularRadius j) ^ 3 := by
      calc
        ‖b1A2LocalRieszDxxx μ x y‖ ≤
            13 * (2 * Real.pi) ^ 3 / (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 := by
          apply (le_div_iff₀ (pow_pos hqpos 3)).2
          simpa only [mul_comm] using hcubic
        _ ≤ 13 * (2 * Real.pi) ^ 3 /
            (b1A2UncutRieszSingularRadius j) ^ 3 := by
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hbpos 3) hb3
    have hΔ : ‖b1A2LowDyadicCutoff j x y -
        b1A2LowDyadicCutoff (j + 1) x y‖ ≤ 2 := by
      calc
        _ ≤ ‖b1A2LowDyadicCutoff j x y‖ +
            ‖b1A2LowDyadicCutoff (j + 1) x y‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_b1A2LowDyadicCutoff_le_one j x y)
          (norm_b1A2LowDyadicCutoff_le_one (j + 1) x y)
        _ = 2 := by norm_num
    unfold b1A2UncutRieszXXXDyadicResidual
    calc
      ‖(2 * b1A2LocalRieszDxxx μ x y) *
          (b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y)‖ =
          2 * ‖b1A2LocalRieszDxxx μ x y‖ *
            ‖b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y‖ := by
        simp only [norm_mul, norm_ofNat]
      _ ≤ 2 * ‖b1A2LocalRieszDxxx μ x y‖ * 2 := by gcongr
      _ = 4 * ‖b1A2LocalRieszDxxx μ x y‖ := by ring
      _ ≤ 4 * (13 * (2 * Real.pi) ^ 3 /
          (b1A2UncutRieszSingularRadius j) ^ 3) := by gcongr
      _ = 52 * (2 * Real.pi) ^ 3 /
          (b1A2UncutRieszSingularRadius j) ^ 3 := by ring
  · rw [b1A2UncutRieszXXXDyadicResidual_eq_zero_of_not_mem_annulus μ j hm,
      norm_zero]
    exact div_nonneg (by positivity)
      (pow_pos (b1A2UncutRieszSingularRadius_pos j) 3).le

/-- **Mass- and shell-uniform untruncated-Riesz numerator.**  The period `L1`
size of the literal third-outer-derivative summand grows only as `2^j`. -/
theorem periodicL1Norm_b1A2UncutRieszXXXDyadicResidual_le {μ : ℝ}
    (hμ : 0 < μ) (j : ℕ) :
    periodicL1Norm (b1A2UncutRieszXXXDyadicResidual μ j) ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  let C : ℝ := 52 * (2 * Real.pi) ^ 3 /
    (b1A2UncutRieszSingularRadius j) ^ 3
  let r : ℝ := b1A2LowCoreAreaRadius j
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos j).le
  have hrhalf : r ≤ 1 / 2 := b1A2LowCoreAreaRadius_le_half j
  have hp := smoothPeriodicLow_b1A2UncutRieszXXXDyadicResidual_periodic hμ j
  have h := periodicL1Norm_le_four_mul_of_centered_support
    (m := b1A2UncutRieszXXXDyadicResidual μ j) hp.1 hp.2 hr hrhalf
    (fun _ _ hx hxc => b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_x hx hxc)
    (fun _ _ hy hyc => b1A2UncutRieszXXXDyadicResidual_eq_zero_of_radius_le_y hy hyc)
    (fun _ _ hx hy => norm_b1A2UncutRieszXXXDyadicResidual_le hμ j hx hy)
  calc
    periodicL1Norm (b1A2UncutRieszXXXDyadicResidual μ j) ≤ 4 * C * r ^ 2 := h
    _ = 26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
      dsimp [C, r, b1A2UncutRieszSingularRadius, b1A2LowCoreAreaRadius]
      have hq : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [Real.pi_ne_zero, hq]
      ring

/-- The full pure-outer third residual is the uncut-Riesz term and the explicit
cutoff correction.  This is the literal product rule for the physical shell. -/
theorem b1A2LowModelZeroDyadicShell_third_outer_eq_uncut_add_correction
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) =
      fun x y => b1A2UncutRieszXXXDyadicResidual μ j x y +
        b1A2CutoffCorrectionXXXDyadicResidual μ j x y := by
  have hR0 := contDiff_b1A2LocalRiesz hμ
  have hDx0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR0
  have hDxx0 : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx0
  have hR : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y)) :=
    contDiff_const.mul hR0
  have hDx : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDx μ x y)) :=
    contDiff_const.mul hDx0
  have hDxx : ContDiff ℝ ∞
      (Function.uncurry (fun x y => 2 * b1A2LocalRieszDxx μ x y)) :=
    contDiff_const.mul hDxx0
  let χ : ℝ → ℝ → ℂ := fun x y =>
    b1A2LowDyadicCutoff j x y - b1A2LowDyadicCutoff (j + 1) x y
  have hχ : ContDiff ℝ ∞ (Function.uncurry χ) :=
    (contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1))
  have hR1 : partialX (fun x y => 2 * b1A2LocalRiesz μ x y) =
      fun x y => 2 * b1A2LocalRieszDx μ x y := by
    rw [Product.partialX_two hR0, partialX_b1A2LocalRiesz hμ]
  have hR2 : partialX (partialX (fun x y => 2 * b1A2LocalRiesz μ x y)) =
      fun x y => 2 * b1A2LocalRieszDxx μ x y := by
    rw [hR1, Product.partialX_two hDx0, partialX_b1A2LocalRieszDx hμ]
  have hR3 : partialX (partialX (partialX
      (fun x y => 2 * b1A2LocalRiesz μ x y))) =
      fun x y => 2 * b1A2LocalRieszDxxx μ x y := by
    rw [hR2, Product.partialX_two hDxx0, partialX_b1A2LocalRieszDxx hμ]
  have hprod := Product.partialXXX_mul hR hχ
  change partialX (partialX (partialX (b1A2LowModelZeroDyadicShell μ j))) =
    fun x y =>
      partialX (partialX (partialX (fun u v => 2 * b1A2LocalRiesz μ u v))) x y *
          χ x y +
        3 * partialX (partialX (fun u v => 2 * b1A2LocalRiesz μ u v)) x y *
          partialX χ x y +
        3 * partialX (fun u v => 2 * b1A2LocalRiesz μ u v) x y *
          partialX (partialX χ) x y +
        (2 * b1A2LocalRiesz μ x y) * partialX (partialX (partialX χ)) x y at hprod
  rw [hR3, hR2, hR1] at hprod
  rw [hprod]
  funext x y
  simp only [b1A2UncutRieszXXXDyadicResidual,
    b1A2CutoffCorrectionXXXDyadicResidual]
  dsimp [χ]
  ring

/-- Smoothness of the literal uncut summand, used to identify its Fourier
coefficient through the proved `L1` majorant. -/
lemma contDiff_b1A2UncutRieszXXXDyadicResidual {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2UncutRieszXXXDyadicResidual μ j)) := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hDx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hDxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hDx
  have hDxxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxxx μ)) := by
    rw [← partialX_b1A2LocalRieszDxx hμ]
    exact contDiff_partialX hDxx
  exact (contDiff_const.mul hDxxx).mul
    ((contDiff_b1A2LowDyadicCutoff j).sub (contDiff_b1A2LowDyadicCutoff (j + 1)))

/-- Every Fourier coefficient of the uncut third-residual numerator has the
same explicit `2^j` majorant as its period `L1` norm. -/
theorem norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_le
    {μ : ℝ} (hμ : 0 < μ) (j : ℕ) (n : TwoIndex) :
    ‖periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n‖ ≤
      26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j := by
  exact (norm_periodicKernel2_le_periodicL1Norm
    (contDiff_b1A2UncutRieszXXXDyadicResidual hμ j).continuous n).trans
      (periodicL1Norm_b1A2UncutRieszXXXDyadicResidual_le hμ j)

/-- **Uncut numerical shell contribution after third oscillation.**  At any
outer spatial scale `R ≤ |n₀|`, its exact normalized Fourier contribution is
at most `3328*(2π)^3*2^j/R^3`, uniformly in the positive mass. -/
theorem norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_div_le
    {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) (j : ℕ) (n : TwoIndex)
    (hn : n 0 ≠ 0) (hscale : R ≤ |(n 0 : ℝ)|) :
    ‖periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3‖ ≤
      3328 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j / R ^ 3 := by
  rw [norm_div, norm_pow, norm_fourier_denominator]
  have hnum := norm_periodicKernel2_b1A2UncutRieszXXXDyadicResidual_le hμ j n
  calc
    ‖periodicKernel2 (b1A2UncutRieszXXXDyadicResidual μ j) n‖ /
        (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 ≤
        (26624 * Real.pi ^ 3 * (2 * Real.pi) ^ 3 * (2 : ℝ) ^ j) /
          (2 * Real.pi * |(n 0 : ℝ)|) ^ 3 :=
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
