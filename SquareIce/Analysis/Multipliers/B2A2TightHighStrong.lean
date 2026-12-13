import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SquareIce.Analysis.Multipliers.B1A2TightHighStrong
import SquareIce.Analysis.Multipliers.B2A2RawL2

/-!
# Mass-uniform high-frequency companion of the literal B2A2 kernel

The fixed tight high cutoff is the same smooth periodic cutoff used for the
off-diagonal B1A2 analysis. On its support the angular frequency radius is at
least `π/8`. The literal B2A2 Mikhlin estimates therefore give mass-uniform
second-order bounds after multiplication by the cutoff. The second-order
Fourier majorant and discrete Young's inequality then give a quantitative
strong `(1,1)` estimate for this high-frequency companion.

This is not an endpoint theorem for the complementary low-frequency piece,
nor for the full untruncated B2A2 convolution.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- First `x` derivative of the literal period-one B2A2 coefficient. -/
def periodicB2A2CoefficientDx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) *
    firstFamilyB2A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Second pure `x` derivative in period-one coordinates. -/
def periodicB2A2CoefficientDxx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
    firstFamilyB2A2D2X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- First `y` derivative of the literal period-one B2A2 coefficient. -/
def periodicB2A2CoefficientDy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) *
    firstFamilyB2A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Second pure `y` derivative in period-one coordinates. -/
def periodicB2A2CoefficientDyy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
    firstFamilyB2A2D2Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Mixed derivative, differentiating first in `y` and then in `x`. -/
def periodicB2A2CoefficientDyx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
    firstFamilyB2A2XY μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma hasDerivAt_periodicB2A2CoefficientDx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2Coefficient μ t y)
      (periodicB2A2CoefficientDx μ x y) x := by
  have h := (hasDerivAt_firstFamilyB2A2_x hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)
  simpa only [Function.comp_def, periodicB2A2Coefficient,
    periodicB2A2CoefficientDx, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul] using h

lemma hasDerivAt_periodicB2A2CoefficientDxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2CoefficientDx μ t y)
      (periodicB2A2CoefficientDxx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB2A2D1X hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB2A2CoefficientDx,
    periodicB2A2CoefficientDxx, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB2A2CoefficientDy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2Coefficient μ x t)
      (periodicB2A2CoefficientDy μ x y) y := by
  have h := (hasDerivAt_firstFamilyB2A2_y hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)
  simpa only [Function.comp_def, periodicB2A2Coefficient,
    periodicB2A2CoefficientDy, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul] using h

lemma hasDerivAt_periodicB2A2CoefficientDyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2CoefficientDy μ x t)
      (periodicB2A2CoefficientDyy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB2A2D1Y hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB2A2CoefficientDy,
    periodicB2A2CoefficientDyy, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h

lemma hasDerivAt_periodicB2A2CoefficientDyx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB2A2CoefficientDy μ t y)
      (periodicB2A2CoefficientDyx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB2A2D1Y_x hμ
    (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB2A2CoefficientDy,
    periodicB2A2CoefficientDyx, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h

lemma partialX_periodicB2A2Coefficient {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB2A2Coefficient μ) = periodicB2A2CoefficientDx μ := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_periodicB2A2Coefficient hμ).differentiable (by simp))]
  exact (hasDerivAt_periodicB2A2CoefficientDx hμ x y).deriv

lemma partialX_periodicB2A2CoefficientDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB2A2CoefficientDx μ) = periodicB2A2CoefficientDxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB2A2CoefficientDx μ)) := by
    rw [← partialX_periodicB2A2Coefficient hμ]
    exact (contDiff_partialX (contDiff_periodicB2A2Coefficient hμ)).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB2A2CoefficientDxx hμ x y).deriv

lemma partialY_periodicB2A2Coefficient {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB2A2Coefficient μ) = periodicB2A2CoefficientDy μ := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_periodicB2A2Coefficient hμ).differentiable (by simp))]
  exact (hasDerivAt_periodicB2A2CoefficientDy hμ x y).deriv

lemma partialY_periodicB2A2CoefficientDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB2A2CoefficientDy μ) = periodicB2A2CoefficientDyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB2A2CoefficientDy μ)) := by
    rw [← partialY_periodicB2A2Coefficient hμ]
    exact (contDiff_partialY (contDiff_periodicB2A2Coefficient hμ)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB2A2CoefficientDyy hμ x y).deriv

lemma partialX_periodicB2A2CoefficientDy {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB2A2CoefficientDy μ) = periodicB2A2CoefficientDyx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB2A2CoefficientDy μ)) := by
    rw [← partialY_periodicB2A2Coefficient hμ]
    exact (contDiff_partialY (contDiff_periodicB2A2Coefficient hμ)).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB2A2CoefficientDyx hμ x y).deriv

lemma contDiff_periodicB2A2CoefficientDx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDx μ)) := by
  rw [← partialX_periodicB2A2Coefficient hμ]
  exact contDiff_partialX (contDiff_periodicB2A2Coefficient hμ)

lemma contDiff_periodicB2A2CoefficientDxx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDxx μ)) := by
  rw [← partialX_periodicB2A2CoefficientDx hμ,
    ← partialX_periodicB2A2Coefficient hμ]
  exact contDiff_partialX (contDiff_partialX (contDiff_periodicB2A2Coefficient hμ))

lemma contDiff_periodicB2A2CoefficientDy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDy μ)) := by
  rw [← partialY_periodicB2A2Coefficient hμ]
  exact contDiff_partialY (contDiff_periodicB2A2Coefficient hμ)

lemma contDiff_periodicB2A2CoefficientDyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDyy μ)) := by
  rw [← partialY_periodicB2A2CoefficientDy hμ,
    ← partialY_periodicB2A2Coefficient hμ]
  exact contDiff_partialY (contDiff_partialY (contDiff_periodicB2A2Coefficient hμ))

lemma contDiff_periodicB2A2CoefficientDyx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A2CoefficientDyx μ)) := by
  rw [← partialX_periodicB2A2CoefficientDy hμ,
    ← partialY_periodicB2A2Coefficient hμ]
  exact contDiff_partialX (contDiff_partialY (contDiff_periodicB2A2Coefficient hμ))

/-- The common first-order Mikhlin numerator for the two B2A2 axes. -/
noncomputable def firstFamilyB2A2C1 : ℝ :=
  2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2

/-- Pure-`x` second-order Mikhlin numerator. -/
noncomputable def firstFamilyB2A2C2X : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
    10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3

/-- Pure-`y` second-order Mikhlin numerator. -/
noncomputable def firstFamilyB2A2C2Y : ℝ :=
  4 * Real.pi * (4 / Real.pi ^ 2)⁻¹ +
    10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3

/-- Mixed second-order Mikhlin numerator. -/
noncomputable def firstFamilyB2A2C2XY : ℝ :=
  2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
    8 * (4 / Real.pi ^ 2)⁻¹ ^ 3

lemma firstFamilyB2A2C1_pos : 0 < firstFamilyB2A2C1 := by
  unfold firstFamilyB2A2C1
  positivity

lemma firstFamilyB2A2C2X_pos : 0 < firstFamilyB2A2C2X := by
  unfold firstFamilyB2A2C2X
  positivity

lemma firstFamilyB2A2C2Y_pos : 0 < firstFamilyB2A2C2Y := by
  unfold firstFamilyB2A2C2Y
  positivity

lemma firstFamilyB2A2C2XY_pos : 0 < firstFamilyB2A2C2XY := by
  unfold firstFamilyB2A2C2XY
  positivity

lemma b2A2_theta_bounds_of_centered {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    |2 * Real.pi * x| ≤ Real.pi ∧ |2 * Real.pi * y| ≤ Real.pi := by
  constructor <;>
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] <;>
    nlinarith [Real.pi_pos]

lemma norm_periodicB2A2CoefficientDx_le_of_cutoff {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB2A2CoefficientDx μ x y‖ ≤ 16 * firstFamilyB2A2C1 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D1X_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB2A2C1 / r ≤ firstFamilyB2A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB2A2C1_pos.le ha hr)
  have hsym : ‖firstFamilyB2A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB2A2C1 * a⁻¹ := hbase.trans hdiv
  rw [periodicB2A2CoefficientDx, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB2A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB2A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 16 * firstFamilyB2A2C1 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero] <;> ring

lemma norm_periodicB2A2CoefficientDy_le_of_cutoff {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB2A2CoefficientDy μ x y‖ ≤ 16 * firstFamilyB2A2C1 := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := norm_firstFamilyB2A2D1Y_le hμ hxθ hyθ hxy
  have hdiv : firstFamilyB2A2C1 / r ≤ firstFamilyB2A2C1 * a⁻¹ := by
    simpa only [pow_one] using
      (constant_div_frequencyRadius_pow_le (k := 1) firstFamilyB2A2C1_pos.le ha hr)
  have hsym : ‖firstFamilyB2A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      firstFamilyB2A2C1 * a⁻¹ := hbase.trans hdiv
  rw [periodicB2A2CoefficientDy, norm_mul]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    2 * Real.pi * ‖firstFamilyB2A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        2 * Real.pi * (firstFamilyB2A2C1 * a⁻¹) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 16 * firstFamilyB2A2C1 := by
      dsimp [a]
      field_simp [Real.pi_ne_zero] <;> ring

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

/-- Period scaling of any second-order Mikhlin bound on the high-cutoff
support. The constant `256 = (2π)²(8/π)²` is explicit. -/
lemma norm_two_pi_sq_mul_le_of_cutoff {F : ℝ → ℝ → ℂ} {C : ℝ} (hC : 0 < C)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y)
    (hF : ∀ {u v : ℝ}, |u| ≤ Real.pi → |v| ≤ Real.pi → (u, v) ≠ 0 →
      ‖F u v‖ ≤ C / frequencyRadius u v ^ 2) :
    ‖(((2 * Real.pi) : ℝ) : ℂ) ^ 2 * F (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
      256 * C := by
  let a := Real.pi / 8
  let r := frequencyRadius (2 * Real.pi * x) (2 * Real.pi * y)
  have hr : a ≤ r := pi_div_eight_le_frequencyRadius_of_cutoff hx hy hρ
  have ha : 0 < a := by dsimp [a]; positivity
  have hrpos : 0 < r := ha.trans_le hr
  have hxy : (2 * Real.pi * x, 2 * Real.pi * y) ≠ 0 :=
    periodic_kernel_point_ne_zero_of_radius_pos hrpos
  obtain ⟨hxθ, hyθ⟩ := b2A2_theta_bounds_of_centered hx hy
  have hbase := hF hxθ hyθ hxy
  have hdiv : C / r ^ 2 ≤ C * a⁻¹ ^ 2 :=
    constant_div_frequencyRadius_pow_le hC.le ha hr
  have hsym : ‖F (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤ C * a⁻¹ ^ 2 :=
    hbase.trans hdiv
  rw [norm_mul, norm_pow]
  have hc : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi) ^ 2 * ‖F (2 * Real.pi * x) (2 * Real.pi * y)‖ ≤
        (2 * Real.pi) ^ 2 * (C * a⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    _ = 256 * C := by
      dsimp [a]
      field_simp [Real.pi_ne_zero] <;> ring

lemma norm_periodicB2A2CoefficientDxx_le_of_cutoff {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB2A2CoefficientDxx μ x y‖ ≤ 256 * firstFamilyB2A2C2X := by
  unfold periodicB2A2CoefficientDxx
  exact norm_two_pi_sq_mul_le_of_cutoff firstFamilyB2A2C2X_pos hx hy hρ
    (fun hu hv huv => by
      simpa only [firstFamilyB2A2C2X] using norm_firstFamilyB2A2D2X_le hμ hu hv huv)

lemma norm_periodicB2A2CoefficientDyy_le_of_cutoff {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB2A2CoefficientDyy μ x y‖ ≤ 256 * firstFamilyB2A2C2Y := by
  unfold periodicB2A2CoefficientDyy
  exact norm_two_pi_sq_mul_le_of_cutoff firstFamilyB2A2C2Y_pos hx hy hρ
    (fun hu hv huv => by
      simpa only [firstFamilyB2A2C2Y] using norm_firstFamilyB2A2D2Y_le hμ hu hv huv)

lemma norm_periodicB2A2CoefficientDyx_le_of_cutoff {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y) :
    ‖periodicB2A2CoefficientDyx μ x y‖ ≤ 256 * firstFamilyB2A2C2XY := by
  unfold periodicB2A2CoefficientDyx
  exact norm_two_pi_sq_mul_le_of_cutoff firstFamilyB2A2C2XY_pos hx hy hρ
    (fun hu hv huv => by
      simpa only [firstFamilyB2A2C2XY] using norm_firstFamilyB2A2XY_le hμ hu hv huv)

/-- Literal tight-high B2A2 multiplier. -/
def b2A2TightHighSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y

lemma contDiff_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b2A2TightHighSymbol μ)) :=
  contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB2A2Coefficient hμ)

lemma periodic_x_b2A2TightHighSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b2A2TightHighSymbol μ x y) 1 := by
  simpa only [Function.Periodic, b2A2TightHighSymbol] using periodicLow_mul
    (periodic_x_b1A2LowHighCutoff y) (periodic_x_periodicB2A2Coefficient μ y)

lemma periodic_y_b2A2TightHighSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b2A2TightHighSymbol μ x) 1 := by
  simpa only [Function.Periodic, b2A2TightHighSymbol] using periodicLow_mul
    (periodic_y_b1A2LowHighCutoff x) (periodic_y_periodicB2A2Coefficient μ x)

/-- First `x` derivative of the cutoff product. -/
def b2A2TightHighDx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y +
    b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y

/-- Second pure `x` derivative of the cutoff product. -/
def b2A2TightHighDxx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX (partialX b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
    2 * partialX b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y +
      b1A2TightHighCutoff x y * periodicB2A2CoefficientDxx μ x y

/-- First `y` derivative of the cutoff product. -/
def b2A2TightHighDy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y +
    b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y

/-- Second pure `y` derivative of the cutoff product. -/
def b2A2TightHighDyy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY (partialY b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
    2 * partialY b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y +
      b1A2TightHighCutoff x y * periodicB2A2CoefficientDyy μ x y

/-- Mixed derivative `∂x∂y` of the cutoff product. -/
def b2A2TightHighDyx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX (partialY b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
    partialY b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y +
      partialX b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y +
        b1A2TightHighCutoff x y * periodicB2A2CoefficientDyx μ x y

lemma partialX_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialX (b2A2TightHighSymbol μ) = b2A2TightHighDx μ := by
  unfold b2A2TightHighSymbol b2A2TightHighDx
  rw [partialX_mul_high contDiff_b1A2TightHighCutoff
    (contDiff_periodicB2A2Coefficient hμ), partialX_periodicB2A2Coefficient hμ]

lemma partialX_b2A2TightHighDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b2A2TightHighDx μ) = b2A2TightHighDxx μ := by
  unfold b2A2TightHighDx b2A2TightHighDxx
  rw [partialX_add_high
    (f := fun x y => partialX b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y)
    ((contDiff_partialX contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB2A2Coefficient hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB2A2CoefficientDx hμ)),
    partialX_mul_high (f := partialX b1A2TightHighCutoff) (g := periodicB2A2Coefficient μ)
      (contDiff_partialX contDiff_b1A2TightHighCutoff)
      (contDiff_periodicB2A2Coefficient hμ),
    partialX_mul_high (f := b1A2TightHighCutoff) (g := periodicB2A2CoefficientDx μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB2A2CoefficientDx hμ),
    partialX_periodicB2A2Coefficient hμ, partialX_periodicB2A2CoefficientDx hμ]
  funext x y
  ring

lemma partialY_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialY (b2A2TightHighSymbol μ) = b2A2TightHighDy μ := by
  unfold b2A2TightHighSymbol b2A2TightHighDy
  rw [partialY_mul_high contDiff_b1A2TightHighCutoff
    (contDiff_periodicB2A2Coefficient hμ), partialY_periodicB2A2Coefficient hμ]

lemma partialY_b2A2TightHighDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (b2A2TightHighDy μ) = b2A2TightHighDyy μ := by
  unfold b2A2TightHighDy b2A2TightHighDyy
  rw [partialY_add_high
    (f := fun x y => partialY b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y)
    ((contDiff_partialY contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB2A2Coefficient hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB2A2CoefficientDy hμ)),
    partialY_mul_high (f := partialY b1A2TightHighCutoff) (g := periodicB2A2Coefficient μ)
      (contDiff_partialY contDiff_b1A2TightHighCutoff)
      (contDiff_periodicB2A2Coefficient hμ),
    partialY_mul_high (f := b1A2TightHighCutoff) (g := periodicB2A2CoefficientDy μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB2A2CoefficientDy hμ),
    partialY_periodicB2A2Coefficient hμ, partialY_periodicB2A2CoefficientDy hμ]
  funext x y
  ring

lemma partialX_b2A2TightHighDy {μ : ℝ} (hμ : 0 < μ) :
    partialX (b2A2TightHighDy μ) = b2A2TightHighDyx μ := by
  unfold b2A2TightHighDy b2A2TightHighDyx
  rw [partialX_add_high
    (f := fun x y => partialY b1A2TightHighCutoff x y * periodicB2A2Coefficient μ x y)
    (g := fun x y => b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y)
    ((contDiff_partialY contDiff_b1A2TightHighCutoff).mul
      (contDiff_periodicB2A2Coefficient hμ))
    (contDiff_b1A2TightHighCutoff.mul (contDiff_periodicB2A2CoefficientDy hμ)),
    partialX_mul_high (f := partialY b1A2TightHighCutoff) (g := periodicB2A2Coefficient μ)
      (contDiff_partialY contDiff_b1A2TightHighCutoff)
      (contDiff_periodicB2A2Coefficient hμ),
    partialX_mul_high (f := b1A2TightHighCutoff) (g := periodicB2A2CoefficientDy μ)
      contDiff_b1A2TightHighCutoff (contDiff_periodicB2A2CoefficientDy hμ),
    partialX_periodicB2A2Coefficient hμ, partialX_periodicB2A2CoefficientDy hμ]
  funext x y
  ring

lemma partialY_b2A2TightHighDx {μ : ℝ} (hμ : 0 < μ) :
    partialY (b2A2TightHighDx μ) = b2A2TightHighDyx μ := by
  rw [← partialX_b2A2TightHighSymbol hμ, ← partialX_b2A2TightHighDy hμ,
    ← partialY_b2A2TightHighSymbol hμ]
  have hf := contDiff_b2A2TightHighSymbol hμ
  funext x y
  simp only [partialX, partialY]
  change (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ)) p (1, 0)) (x, y)) (0, 1) =
    (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ)) p (0, 1)) (x, y)) (1, 0)
  have hfd : DifferentiableAt ℝ
      (fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ))) (x, y) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x, y)
  rw [fderiv_clm_apply hfd (differentiableAt_const ((0 : ℝ), (1 : ℝ))),
    fderiv_clm_apply hfd (differentiableAt_const ((1 : ℝ), (0 : ℝ)))]
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := (x, y)) (n := (∞ : ℕ∞ω))
    (by rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top) (1, 0) (0, 1)
  simpa using hsym.symm

/-- The genuine second-order derivative and periodicity data. -/
theorem periodicMixedSecondOrder_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    PeriodicMixedSecondOrder (b2A2TightHighSymbol μ)
      (b2A2TightHighDx μ) (b2A2TightHighDxx μ)
      (b2A2TightHighDy μ) (b2A2TightHighDyy μ) (b2A2TightHighDyx μ) := by
  have h := periodicMixedSecondOrder_of_contDiff (contDiff_b2A2TightHighSymbol hμ)
    (periodic_x_b2A2TightHighSymbol μ) (periodic_y_b2A2TightHighSymbol μ)
  rw [partialX_b2A2TightHighSymbol hμ, partialX_b2A2TightHighDx hμ,
    partialY_b2A2TightHighSymbol hμ, partialY_b2A2TightHighDy hμ,
    partialY_b2A2TightHighDx hμ] at h
  exact h

lemma norm_b2A2TightHighSymbol_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2TightHighSymbol μ x y‖ ≤ 1 := by
  rw [b2A2TightHighSymbol, norm_mul]
  calc
    ‖b1A2TightHighCutoff x y‖ * ‖periodicB2A2Coefficient μ x y‖ ≤ 1 * 1 :=
      mul_le_mul (norm_b1A2TightHighCutoff_le_one x y)
        (norm_periodicB2A2Coefficient_le_one hμ x y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end
end SquareIce.MassiveMultiplier


namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

/-- A common mass-independent second-derivative budget for the three B2A2
second-order Mikhlin estimates. -/
noncomputable def firstFamilyB2A2C2 : ℝ :=
  firstFamilyB2A2C2X + firstFamilyB2A2C2Y + firstFamilyB2A2C2XY

lemma firstFamilyB2A2C2_pos : 0 < firstFamilyB2A2C2 := by
  unfold firstFamilyB2A2C2
  have hx := firstFamilyB2A2C2X_pos
  have hy := firstFamilyB2A2C2Y_pos
  have hxy := firstFamilyB2A2C2XY_pos
  positivity

lemma firstFamilyB2A2C2X_le : firstFamilyB2A2C2X ≤ firstFamilyB2A2C2 := by
  unfold firstFamilyB2A2C2
  have hy := firstFamilyB2A2C2Y_pos.le
  have hxy := firstFamilyB2A2C2XY_pos.le
  linarith

lemma firstFamilyB2A2C2Y_le : firstFamilyB2A2C2Y ≤ firstFamilyB2A2C2 := by
  unfold firstFamilyB2A2C2
  have hx := firstFamilyB2A2C2X_pos.le
  have hxy := firstFamilyB2A2C2XY_pos.le
  linarith

lemma firstFamilyB2A2C2XY_le : firstFamilyB2A2C2XY ≤ firstFamilyB2A2C2 := by
  unfold firstFamilyB2A2C2
  have hx := firstFamilyB2A2C2X_pos.le
  have hy := firstFamilyB2A2C2Y_pos.le
  linarith

/-- Fixed second-order budget for the tight-high B2A2 cutoff product. -/
noncomputable def b2A2TightHighSecondDerivativeBound : ℝ :=
  b1A2TightHighCutoffSecondOrderBound +
    32 * b1A2TightHighCutoffSecondOrderBound * firstFamilyB2A2C1 +
      256 * firstFamilyB2A2C2

lemma b2A2TightHighSecondDerivativeBound_nonneg :
    0 ≤ b2A2TightHighSecondDerivativeBound := by
  unfold b2A2TightHighSecondDerivativeBound
  have hK := b1A2TightHighCutoffSecondOrderBound_nonneg
  have hC1 := firstFamilyB2A2C1_pos.le
  have hC2 := firstFamilyB2A2C2_pos.le
  positivity

/-- Mixed partials of the fixed smooth cutoff commute. -/
lemma partialXY_comm_b1A2TightHighCutoff :
    partialX (partialY b1A2TightHighCutoff) = partialY (partialX b1A2TightHighCutoff) := by
  have hf := contDiff_b1A2TightHighCutoff
  funext x y
  simp only [partialX, partialY]
  change (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry b1A2TightHighCutoff) p (0, 1)) (x, y)) (1, 0) =
    (fderiv ℝ (fun p : ℝ × ℝ =>
      fderiv ℝ (Function.uncurry b1A2TightHighCutoff) p (1, 0)) (x, y)) (0, 1)
  have hfd : DifferentiableAt ℝ
      (fderiv ℝ (Function.uncurry b1A2TightHighCutoff)) (x, y) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x, y)
  rw [fderiv_clm_apply hfd (differentiableAt_const ((0 : ℝ), (1 : ℝ))),
    fderiv_clm_apply hfd (differentiableAt_const ((1 : ℝ), (0 : ℝ)))]
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := (x, y)) (n := (∞ : ℕ∞ω))
    (by rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top) (1, 0) (0, 1)
  simpa using hsym

/-- The literal tight-high B2A2 symbol is locally zero below the cutoff. -/
lemma b2A2TightHighSymbol_eventuallyEq_zero {μ : ℝ} {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) :
    Function.uncurry (b2A2TightHighSymbol μ) =ᶠ[𝓝 (x, y)] 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  filter_upwards [hopen.mem_nhds hρ] with p hp
  change b1A2TightHighCutoff p.1 p.2 * periodicB2A2Coefficient μ p.1 p.2 = 0
  have hc : b1A2TightHighCutoff p.1 p.2 = 0 := by
    unfold b1A2TightHighCutoff
    rw [b1A2LowHighCutoffReal_eq_zero hp.le]
    exact Complex.ofReal_zero
  rw [hc, zero_mul]

lemma b2A2TightHighDxx_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b2A2TightHighDxx μ x y = 0 := by
  rw [← partialX_b2A2TightHighDx hμ, ← partialX_b2A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b2A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ)) p (1, 0) = 0
    rw [(b2A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b2A2TightHighSymbol μ))) (x, y) (1, 0) = 0
  rw [hev.fderiv_eq]
  simp

lemma b2A2TightHighDyy_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b2A2TightHighDyy μ x y = 0 := by
  rw [← partialY_b2A2TightHighDy hμ, ← partialY_b2A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialY (b2A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ)) p (0, 1) = 0
    rw [(b2A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialY (b2A2TightHighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

lemma b2A2TightHighDyx_eq_zero_of_rho_lt {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2CutoffRho x y < (1 / 16 : ℝ)) : b2A2TightHighDyx μ x y = 0 := by
  rw [← partialY_b2A2TightHighDx hμ, ← partialX_b2A2TightHighSymbol hμ]
  have hopen : IsOpen {p : ℝ × ℝ | b1A2CutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt continuous_b1A2CutoffRho continuous_const
  have hev : Function.uncurry (partialX (b2A2TightHighSymbol μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    change fderiv ℝ (Function.uncurry (b2A2TightHighSymbol μ)) p (1, 0) = 0
    rw [(b2A2TightHighSymbol_eventuallyEq_zero hp).fderiv_eq]
    simp
  change fderiv ℝ (Function.uncurry (partialX (b2A2TightHighSymbol μ))) (x, y) (0, 1) = 0
  rw [hev.fderiv_eq]
  simp

lemma norm_b2A2TightHighDxx_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b2A2TightHighDxx μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b2A2TightHighDxx_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b2A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b2A2TightHighDxx
    calc
      ‖partialX (partialX b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
          2 * partialX b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y +
          b1A2TightHighCutoff x y * periodicB2A2CoefficientDxx μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2X) :=
        norm_second_product_three_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialXX_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2Coefficient_le_one hμ x y)
          (norm_partialX_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2CoefficientDx_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB2A2CoefficientDxx_le_of_cutoff hμ hx hy hρ)
      _ ≤ b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2) := by
          gcongr
          exact firstFamilyB2A2C2X_le
      _ = b2A2TightHighSecondDerivativeBound := by
        unfold b2A2TightHighSecondDerivativeBound
        ring

lemma norm_b2A2TightHighDyy_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b2A2TightHighDyy μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b2A2TightHighDyy_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b2A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b2A2TightHighDyy
    calc
      ‖partialY (partialY b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
          2 * partialY b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y +
          b1A2TightHighCutoff x y * periodicB2A2CoefficientDyy μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2Y) :=
        norm_second_product_three_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialYY_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2Coefficient_le_one hμ x y)
          (norm_partialY_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2CoefficientDy_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB2A2CoefficientDyy_le_of_cutoff hμ hx hy hρ)
      _ ≤ b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2) := by
          gcongr
          exact firstFamilyB2A2C2Y_le
      _ = b2A2TightHighSecondDerivativeBound := by
        unfold b2A2TightHighSecondDerivativeBound
        ring

lemma norm_b2A2TightHighDyx_le_of_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖b2A2TightHighDyx μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  by_cases hlow : b1A2CutoffRho x y < (1 / 16 : ℝ)
  · rw [b2A2TightHighDyx_eq_zero_of_rho_lt hμ hlow, norm_zero]
    exact b2A2TightHighSecondDerivativeBound_nonneg
  · have hρ : (1 / 16 : ℝ) ≤ b1A2CutoffRho x y := le_of_not_gt hlow
    unfold b2A2TightHighDyx
    rw [partialXY_comm_b1A2TightHighCutoff]
    calc
      ‖partialY (partialX b1A2TightHighCutoff) x y * periodicB2A2Coefficient μ x y +
          partialY b1A2TightHighCutoff x y * periodicB2A2CoefficientDx μ x y +
          partialX b1A2TightHighCutoff x y * periodicB2A2CoefficientDy μ x y +
          b1A2TightHighCutoff x y * periodicB2A2CoefficientDyx μ x y‖ ≤
          b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2XY) :=
        norm_second_product_four_le b1A2TightHighCutoffSecondOrderBound_nonneg
          (norm_partialXY_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2Coefficient_le_one hμ x y)
          (norm_partialY_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2CoefficientDx_le_of_cutoff hμ hx hy hρ)
          (norm_partialX_b1A2TightHighCutoff_le x y)
          (norm_periodicB2A2CoefficientDy_le_of_cutoff hμ hx hy hρ)
          (norm_b1A2TightHighCutoff_le_one x y)
          (norm_periodicB2A2CoefficientDyx_le_of_cutoff hμ hx hy hρ)
      _ ≤ b1A2TightHighCutoffSecondOrderBound * 1 +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            b1A2TightHighCutoffSecondOrderBound * (16 * firstFamilyB2A2C1) +
            1 * (256 * firstFamilyB2A2C2) := by
          gcongr
          exact firstFamilyB2A2C2XY_le
      _ = b2A2TightHighSecondDerivativeBound := by
        unfold b2A2TightHighSecondDerivativeBound
        ring

/-- Global pure-`x` second derivative estimate, uniform for every positive mass. -/
theorem norm_b2A2TightHighDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2TightHighDxx μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b2A2TightHighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b2A2TightHighSymbol hμ)
  rw [partialX_b2A2TightHighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b2A2TightHighDxx μ) _ _
    (fun u v hu hv => norm_b2A2TightHighDxx_le_of_centered hμ hu hv)
  · exact hdata.periodic_x_mx2
  · intro u
    rw [← partialX_b2A2TightHighDx hμ]
    exact periodicY_partialX (hmx.differentiable (by simp)) hdata.periodic_y_mx u

/-- Global pure-`y` second derivative estimate, with the same fixed bound. -/
theorem norm_b2A2TightHighDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2TightHighDyy μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  have hm := contDiff_b2A2TightHighSymbol hμ
  have hmy := contDiff_partialY hm
  rw [partialY_b2A2TightHighSymbol hμ] at hmy
  have hpx : ∀ v, Function.Periodic (fun u => b2A2TightHighDy μ u v) 1 := by
    intro v
    rw [← partialY_b2A2TightHighSymbol hμ]
    exact periodicX_partialY (hm.differentiable (by simp))
      (periodic_x_b2A2TightHighSymbol μ) v
  have hpy : ∀ u, Function.Periodic (b2A2TightHighDy μ u) 1 := by
    intro u
    rw [← partialY_b2A2TightHighSymbol hμ]
    exact periodicY_partialY (hm.differentiable (by simp))
      (periodic_y_b2A2TightHighSymbol μ) u
  apply norm_le_of_periodic_two_of_centered
    (f := b2A2TightHighDyy μ) _ _
    (fun u v hu hv => norm_b2A2TightHighDyy_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b2A2TightHighDy hμ]
    exact periodicX_partialY (hmy.differentiable (by simp)) hpx v
  · intro u
    rw [← partialY_b2A2TightHighDy hμ]
    exact periodicY_partialY (hmy.differentiable (by simp)) hpy u

/-- Global mixed second derivative estimate, again with the same fixed bound. -/
theorem norm_b2A2TightHighDyx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b2A2TightHighDyx μ x y‖ ≤ b2A2TightHighSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_b2A2TightHighSymbol hμ
  have hmx := contDiff_partialX (contDiff_b2A2TightHighSymbol hμ)
  rw [partialX_b2A2TightHighSymbol hμ] at hmx
  apply norm_le_of_periodic_two_of_centered
    (f := b2A2TightHighDyx μ) _ _
    (fun u v hu hv => norm_b2A2TightHighDyx_le_of_centered hμ hu hv)
  · intro v
    rw [← partialY_b2A2TightHighDx hμ]
    exact periodicX_partialY (hmx.differentiable (by simp)) hdata.periodic_x_mx v
  · intro u
    rw [← partialY_b2A2TightHighDx hμ]
    exact periodicY_partialY (hmx.differentiable (by simp)) hdata.periodic_y_mx u

/-- Exact mass-independent constant supplied by the second-order Fourier majorant. -/
noncomputable def b2A2TightHighL1Bound : ℝ :=
  1 + (b2A2TightHighSecondDerivativeBound / (2 * Real.pi) ^ 2 +
      b2A2TightHighSecondDerivativeBound / (2 * Real.pi) ^ 2) *
        (∑' n : ℤ, quadraticWeightSecondOrder n) +
    ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
        quadraticWeightSecondOrder (n 1)) +
      (2 * Real.pi)⁻¹ ^ 4 * b2A2TightHighSecondDerivativeBound ^ 2) / 2

/-- **Quantitative absolute summability of the literal tight-high B2A2 kernel.**
The real constant is independent of the positive mass. -/
theorem summable_periodicKernel2_b2A2TightHighSymbol_and_tsum_le {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b2A2TightHighSymbol μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b2A2TightHighSymbol μ) n‖) ≤
        b2A2TightHighL1Bound := by
  unfold b2A2TightHighL1Bound
  apply summable_periodicKernel2_secondOrder_and_tsum_le
    (periodicMixedSecondOrder_b2A2TightHighSymbol hμ) (by norm_num : (0 : ℝ) ≤ 1)
    b2A2TightHighSecondDerivativeBound_nonneg b2A2TightHighSecondDerivativeBound_nonneg
  · intro x _ y _
    exact norm_b2A2TightHighSymbol_le_one hμ x y
  · intro x _ y _
    exact norm_b2A2TightHighDxx_le hμ x y
  · intro x _ y _
    exact norm_b2A2TightHighDyy_le hμ x y
  · intro x _ y _
    exact norm_b2A2TightHighDyx_le hμ x y

/-- **Mass-uniform strong `(1,1)` estimate for the literal raw high companion.**
This is not an estimate for the complementary low kernel or for full B2A2. -/
theorem hasStrongType_one_one_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ)))
      1 1 Measure.count Measure.count (ENNReal.ofReal b2A2TightHighL1Bound) := by
  obtain ⟨hsum, hbound⟩ := summable_periodicKernel2_b2A2TightHighSymbol_and_tsum_le hμ
  intro f hf
  obtain ⟨hmeas, hnorm⟩ := hasStrongType_one_one_kernelConvolution_of_summable hsum f hf
  refine ⟨hmeas, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbound) (by positivity)

/-- The exact complementary low-frequency B2A2 symbol. -/
def b2A2LowSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * periodicB2A2Coefficient μ x y

lemma contDiff_b2A2LowSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b2A2LowSymbol μ)) :=
  contDiff_b1A2LowCutoff.mul (contDiff_periodicB2A2Coefficient hμ)

lemma periodic_x_b2A2LowSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b2A2LowSymbol μ x y) 1 := by
  simpa only [Function.Periodic, b2A2LowSymbol] using periodicLow_mul
    (periodic_x_b1A2LowCutoff y) (periodic_x_periodicB2A2Coefficient μ y)

lemma periodic_y_b2A2LowSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b2A2LowSymbol μ x) 1 := by
  simpa only [Function.Periodic, b2A2LowSymbol] using periodicLow_mul
    (periodic_y_b1A2LowCutoff x) (periodic_y_periodicB2A2Coefficient μ x)

lemma smoothPeriodicLow_b2A2LowSymbol {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b2A2LowSymbol μ) :=
  ⟨contDiff_b2A2LowSymbol hμ, periodic_x_b2A2LowSymbol μ, periodic_y_b2A2LowSymbol μ⟩

lemma smoothPeriodicLow_b2A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    SmoothPeriodicLow (b2A2TightHighSymbol μ) :=
  ⟨contDiff_b2A2TightHighSymbol hμ, periodic_x_b2A2TightHighSymbol μ,
    periodic_y_b2A2TightHighSymbol μ⟩

/-- Pointwise complementary-cutoff partition of the literal B2A2 coefficient. -/
theorem b2A2TightHigh_add_low (μ : ℝ) (x y : ℝ) :
    b2A2TightHighSymbol μ x y + b2A2LowSymbol μ x y = periodicB2A2Coefficient μ x y := by
  unfold b2A2TightHighSymbol b2A2LowSymbol b1A2LowCutoff b1A2LowCutoffReal
  push_cast
  ring

/-- Exact Fourier-kernel high/low partition of the untruncated raw B2A2 kernel. -/
theorem periodicB2A2Kernel_eq_tightHigh_add_low {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    periodicB2A2Kernel μ n = periodicKernel2 (b2A2TightHighSymbol μ) n +
      periodicKernel2 (b2A2LowSymbol μ) n := by
  rw [periodicB2A2Kernel_eq_periodicKernel2 hμ]
  rw [show periodicB2A2Coefficient μ = fun x y =>
      b2A2TightHighSymbol μ x y + b2A2LowSymbol μ x y from
    funext fun x => funext fun y => (b2A2TightHigh_add_low μ x y).symm]
  exact periodicKernel2_add_low (contDiff_b2A2TightHighSymbol hμ).continuous
    (contDiff_b2A2LowSymbol hμ).continuous n

lemma summable_periodicKernel2_b2A2LowSymbol {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b2A2LowSymbol μ)) :=
  summable_periodicKernel2_of_smoothPeriodicLow (smoothPeriodicLow_b2A2LowSymbol hμ)

/-- Conditional raw weak-`(1,1)` reduction. The only hypothesis is the
precisely identified complementary low kernel; the high constant is fixed.
No phase-space or stationary-action transference is asserted. -/
theorem hasWeakType_one_one_periodicB2A2Kernel_of_low {μ : ℝ} (hμ : 0 < μ)
    {cL : ℝ≥0∞}
    (hL : HasWeakType (kernelConvolution (periodicKernel2 (b2A2LowSymbol μ)))
      1 1 Measure.count Measure.count cL) :
    HasWeakType (kernelConvolution (periodicB2A2Kernel μ)) 1 1 Measure.count Measure.count
      (2 * (ENNReal.ofReal b2A2TightHighL1Bound + cL)) := by
  have hH := (hasStrongType_one_one_b2A2TightHighSymbol hμ).hasWeakType (by norm_num)
  have hadd := hasWeakType_one_one_add_low hH hL
  have hsH := (summable_periodicKernel2_b2A2TightHighSymbol_and_tsum_le hμ).1
  have hsL := summable_periodicKernel2_b2A2LowSymbol hμ
  intro f hf
  have h := hadd f hf
  have heq : kernelConvolution (periodicB2A2Kernel μ) f = fun n =>
      kernelConvolution (periodicKernel2 (b2A2TightHighSymbol μ)) f n +
        kernelConvolution (periodicKernel2 (b2A2LowSymbol μ)) f n := by
    funext n
    rw [show periodicB2A2Kernel μ = fun k => periodicKernel2 (b2A2TightHighSymbol μ) k +
        periodicKernel2 (b2A2LowSymbol μ) k from
      funext (periodicB2A2Kernel_eq_tightHigh_add_low hμ)]
    exact kernelConvolution_add_kernel_low hsH hsL hf n
  rw [heq]
  exact h

end
end SquareIce.MassiveMultiplier
