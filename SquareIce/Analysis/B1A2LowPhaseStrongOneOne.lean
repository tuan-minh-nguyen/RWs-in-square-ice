import SquareIce.Analysis.B1A2LowFrequency
import SquareIce.Analysis.B1A2HighSummability

/-!
# Mass-uniform analysis of the literal low phase remainder

The phase error is kept as `b1A2LowPhase - b1A2LowPhaseTaylor`.  Near an
integer frequency its exact trigonometric form has only quadratic and cubic
terms.  The local Riesz factor is differentiated with its literal sine
variables; the estimates below use the cancellation in the product, not a
mass-uniform derivative bound for the Riesz factor by itself.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The unchanged second-order error in the trigonometric phase. -/
def b1A2LowPhaseError (x y : ℝ) : ℂ :=
  b1A2LowPhase x y - b1A2LowPhaseTaylor x y

lemma contDiff_b1A2LowPhaseError :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowPhaseError) :=
  contDiff_b1A2LowPhase.sub contDiff_b1A2LowPhaseTaylor

lemma periodic_x_b1A2LowPhaseError (y : ℝ) :
    Function.Periodic (fun x => b1A2LowPhaseError x y) 1 := by
  intro x
  exact congrArg₂ (· - ·) (periodic_x_b1A2LowPhase y x)
    (periodic_x_b1A2LowPhaseTaylor y x)

lemma periodic_y_b1A2LowPhaseError (x : ℝ) :
    Function.Periodic (b1A2LowPhaseError x) 1 := by
  intro y
  exact congrArg₂ (· - ·) (periodic_y_b1A2LowPhase x y)
    (periodic_y_b1A2LowPhaseTaylor x y)

/-- Exact quadratic/cubic form of the literal phase error. -/
theorem b1A2LowPhaseError_eq_trig (x y : ℝ) :
    b1A2LowPhaseError x y =
      (((Real.cos (2 * Real.pi * x) - 1) +
          (Real.cos (2 * Real.pi * (x + y)) - 1) : ℝ) : ℂ) +
        Complex.I *
          ((Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * y) - 1) +
            Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * x) - 1) : ℝ) : ℂ) := by
  unfold b1A2LowPhaseError b1A2LowPhase b1A2LowPhaseTaylor
    firstFamilyB1A2Poly b1A2LocalSine
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin,
    show 2 * Real.pi * (x + y) = 2 * Real.pi * x + 2 * Real.pi * y by ring]
  simp only [Real.sin_add, Real.cos_add]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The product of the fixed low cutoff and the unchanged phase error. -/
def b1A2LowPhaseCutoffError (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * b1A2LowPhaseError x y

lemma contDiff_b1A2LowPhaseCutoffError :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowPhaseCutoffError) :=
  contDiff_b1A2LowCutoff.mul contDiff_b1A2LowPhaseError

lemma periodic_x_b1A2LowPhaseCutoffError (y : ℝ) :
    Function.Periodic (fun x => b1A2LowPhaseCutoffError x y) 1 := by
  intro x
  exact congrArg₂ (· * ·) (periodic_x_b1A2LowCutoff y x)
    (periodic_x_b1A2LowPhaseError y x)

lemma periodic_y_b1A2LowPhaseCutoffError (x : ℝ) :
    Function.Periodic (b1A2LowPhaseCutoffError x) 1 := by
  intro y
  exact congrArg₂ (· * ·) (periodic_y_b1A2LowCutoff x y)
    (periodic_y_b1A2LowPhaseError x y)

lemma b1A2LowPhaseRemainder_eq_cutoffError_mul (μ : ℝ) (x y : ℝ) :
    b1A2LowPhaseRemainder μ x y =
      b1A2LowPhaseCutoffError x y * b1A2LocalRiesz μ x y := rfl

/-- A useful elementary quadratic bound, with no small-angle hypothesis. -/
lemma abs_cos_sub_one_le_sq (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 := by
  rw [cos_eq_one_sub_two_sin_sq]
  have hs : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
  rw [abs_of_nonpos (by nlinarith : 1 - 2 * Real.sin (t / 2) ^ 2 - 1 ≤ 0)]
  nlinarith

/-- Derivative of the exact phase error, in the original exponential
normalization. -/
def b1A2LowPhaseErrorDx (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) * Complex.I * b1A2LowPhase x y -
    2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ) * Real.cos (2 * Real.pi * x)

/-- Second pure-`x` derivative of the exact phase error. -/
def b1A2LowPhaseErrorDxx (x y : ℝ) : ℂ :=
  -(((2 * Real.pi) : ℝ) : ℂ) ^ 2 * b1A2LowPhase x y +
    2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * Real.sin (2 * Real.pi * x)

/-- Derivative of the exact phase error in `y`. -/
def b1A2LowPhaseErrorDy (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) * Complex.I *
      (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y)) -
    Complex.I * (((2 * Real.pi) : ℝ) : ℂ) * Real.cos (2 * Real.pi * y)

/-- Second pure-`y` derivative of the exact phase error. -/
def b1A2LowPhaseErrorDyy (x y : ℝ) : ℂ :=
  -(((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
      (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y)) +
    Complex.I * (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * Real.sin (2 * Real.pi * y)

/-- Mixed derivative of the exact phase error. -/
def b1A2LowPhaseErrorDxy (x y : ℝ) : ℂ :=
  -(((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
    (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y))

lemma hasDerivAt_phase_angle (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 * Real.pi)

lemma hasDerivAt_unitExp_phase_angle (x : ℝ) :
    HasDerivAt (fun t : ℝ => unitExp (2 * Real.pi * t))
      ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I * unitExp (2 * Real.pi * x)) x := by
  have h := (hasDerivAt_unitExp (2 * Real.pi * x)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_phase_angle x)
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using h

lemma hasDerivAt_b1A2LowPhaseError_x (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhaseError t y)
      (b1A2LowPhaseErrorDx x y) x := by
  have he := hasDerivAt_unitExp_phase_angle x
  have hp : HasDerivAt (fun t => b1A2LowPhase t y)
      ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I * b1A2LowPhase x y) x := by
    unfold b1A2LowPhase firstFamilyB1A2Poly
    simpa only [mul_assoc] using he.mul_const (unitExp (2 * Real.pi * y) + 1)
  have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      ((2 * Real.pi) * Real.cos (2 * Real.pi * x)) x := by
    simpa only [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x (hasDerivAt_phase_angle x)
  have ht : HasDerivAt (fun t => b1A2LowPhaseTaylor t y)
      (2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ) * Real.cos (2 * Real.pi * x)) x := by
    unfold b1A2LowPhaseTaylor b1A2LocalSine
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm,
      mul_left_comm, mul_assoc] using
      ((hs.ofReal_comp.const_mul (2 * Complex.I)).const_add 2).add_const
        (Complex.I * (Real.sin (2 * Real.pi * y) : ℂ))
  change HasDerivAt ((fun t => b1A2LowPhase t y) - (fun t => b1A2LowPhaseTaylor t y))
    (b1A2LowPhaseErrorDx x y) x
  simpa only [b1A2LowPhaseErrorDx, mul_comm, mul_left_comm, mul_assoc] using hp.sub ht

lemma hasDerivAt_b1A2LowPhase_x (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhase t y)
      ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I * b1A2LowPhase x y) x := by
  have he := hasDerivAt_unitExp_phase_angle x
  unfold b1A2LowPhase firstFamilyB1A2Poly
  simpa only [mul_assoc] using he.mul_const (unitExp (2 * Real.pi * y) + 1)

lemma hasDerivAt_cos_phase_angle (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * x)) x := by
  have h := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x (hasDerivAt_phase_angle x)
  simpa only [Function.comp_def, mul_comm, mul_left_comm, mul_assoc, mul_neg,
    neg_mul] using h

lemma hasDerivAt_sin_phase_angle (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      ((2 * Real.pi) * Real.cos (2 * Real.pi * x)) x := by
  have h := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x (hasDerivAt_phase_angle x)
  simpa only [Function.comp_def, mul_comm] using h

lemma hasDerivAt_unitExp_phase_product_y (x y : ℝ) :
    HasDerivAt (fun t => unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * t))
      ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I *
        (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y))) y := by
  have h := (hasDerivAt_unitExp_phase_angle y).const_mul (unitExp (2 * Real.pi * x))
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

lemma hasDerivAt_b1A2LowPhase_y (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhase x t)
      ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I *
        (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y))) y := by
  unfold b1A2LowPhase firstFamilyB1A2Poly
  have h := ((hasDerivAt_unitExp_phase_angle y).add_const 1).const_mul
    (unitExp (2 * Real.pi * x))
  simpa only [mul_add, mul_one, mul_comm, mul_left_comm, mul_assoc] using h

lemma hasDerivAt_b1A2LowPhaseError_y (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhaseError x t)
      (b1A2LowPhaseErrorDy x y) y := by
  have hp := hasDerivAt_b1A2LowPhase_y x y
  have hc := (hasDerivAt_sin_phase_angle y).ofReal_comp
  have ht : HasDerivAt (fun t => b1A2LowPhaseTaylor x t)
      (Complex.I * (((2 * Real.pi) : ℝ) : ℂ) * Real.cos (2 * Real.pi * y)) y := by
    unfold b1A2LowPhaseTaylor b1A2LocalSine
    have h := ((hc.const_mul Complex.I).const_add
      (2 + 2 * Complex.I * (Real.sin (2 * Real.pi * x) : ℂ)))
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_comm, mul_left_comm, mul_assoc] using h
  change HasDerivAt ((fun t => b1A2LowPhase x t) - (fun t => b1A2LowPhaseTaylor x t))
    (b1A2LowPhaseErrorDy x y) y
  simpa only [b1A2LowPhaseErrorDy, mul_comm, mul_left_comm, mul_assoc] using hp.sub ht

lemma hasDerivAt_b1A2LowPhaseErrorDxx (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhaseErrorDx t y)
      (b1A2LowPhaseErrorDxx x y) x := by
  have hp := (hasDerivAt_b1A2LowPhase_x x y).const_mul
    ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  have hc := ((hasDerivAt_cos_phase_angle x).ofReal_comp).const_mul
    (2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ))
  have h := hp.sub hc
  unfold b1A2LowPhaseErrorDx b1A2LowPhaseErrorDxx
  convert h using 1 <;> try rfl
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_b1A2LowPhaseErrorDyy (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhaseErrorDy x t)
      (b1A2LowPhaseErrorDyy x y) y := by
  have hp := (hasDerivAt_unitExp_phase_product_y x y).const_mul
    ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  have hc := ((hasDerivAt_cos_phase_angle y).ofReal_comp).const_mul
    (Complex.I * (((2 * Real.pi) : ℝ) : ℂ))
  have h := hp.sub hc
  unfold b1A2LowPhaseErrorDy b1A2LowPhaseErrorDyy
  convert h using 1 <;> try rfl
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_b1A2LowPhaseErrorDxy (x y : ℝ) :
    HasDerivAt (fun t => b1A2LowPhaseErrorDx x t)
      (b1A2LowPhaseErrorDxy x y) y := by
  have hp := (hasDerivAt_b1A2LowPhase_y x y).const_mul
    ((((2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  have h := hp.sub_const
    (2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ) * Real.cos (2 * Real.pi * x))
  unfold b1A2LowPhaseErrorDx b1A2LowPhaseErrorDxy
  convert h using 1 <;> try rfl
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma partialX_b1A2LowPhaseError :
    partialX b1A2LowPhaseError = b1A2LowPhaseErrorDx := by
  funext x y
  rw [partialX_eq_deriv (contDiff_b1A2LowPhaseError.differentiable (by simp))]
  exact (hasDerivAt_b1A2LowPhaseError_x x y).deriv

lemma partialY_b1A2LowPhaseError :
    partialY b1A2LowPhaseError = b1A2LowPhaseErrorDy := by
  funext x y
  rw [partialY_eq_deriv (contDiff_b1A2LowPhaseError.differentiable (by simp))]
  exact (hasDerivAt_b1A2LowPhaseError_y x y).deriv

lemma partialX_b1A2LowPhaseErrorDx :
    partialX b1A2LowPhaseErrorDx = b1A2LowPhaseErrorDxx := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry b1A2LowPhaseErrorDx) := by
    rw [← partialX_b1A2LowPhaseError]
    exact (contDiff_partialX contDiff_b1A2LowPhaseError).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2LowPhaseErrorDxx x y).deriv

lemma partialY_b1A2LowPhaseErrorDy :
    partialY b1A2LowPhaseErrorDy = b1A2LowPhaseErrorDyy := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry b1A2LowPhaseErrorDy) := by
    rw [← partialY_b1A2LowPhaseError]
    exact (contDiff_partialY contDiff_b1A2LowPhaseError).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LowPhaseErrorDyy x y).deriv

lemma partialY_b1A2LowPhaseErrorDx :
    partialY b1A2LowPhaseErrorDx = b1A2LowPhaseErrorDxy := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry b1A2LowPhaseErrorDx) := by
    rw [← partialX_b1A2LowPhaseError]
    exact (contDiff_partialX contDiff_b1A2LowPhaseError).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LowPhaseErrorDxy x y).deriv

/-- First `x` derivative of the literal real local Riesz factor. -/
def b1A2LocalRieszRealDx (μ x y : ℝ) : ℝ :=
  2 * (2 * Real.pi) * (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
    (μ + Real.sin (2 * Real.pi * y) ^ 2) / b1A2LocalDenominator μ x y ^ 2)

/-- First `y` derivative of the literal real local Riesz factor. -/
def b1A2LocalRieszRealDy (μ x y : ℝ) : ℝ :=
  -2 * (2 * Real.pi) * (Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
    Real.sin (2 * Real.pi * x) ^ 2 / b1A2LocalDenominator μ x y ^ 2)

/-- Second pure-`x` derivative of the literal real local Riesz factor. -/
def b1A2LocalRieszRealDxx (μ x y : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ 2 * ((Real.cos (2 * Real.pi * x) ^ 2 -
      Real.sin (2 * Real.pi * x) ^ 2) * (μ + Real.sin (2 * Real.pi * y) ^ 2) /
      b1A2LocalDenominator μ x y ^ 2) -
    8 * (2 * Real.pi) ^ 2 * (Real.sin (2 * Real.pi * x) ^ 2 *
      Real.cos (2 * Real.pi * x) ^ 2 * (μ + Real.sin (2 * Real.pi * y) ^ 2) /
      b1A2LocalDenominator μ x y ^ 3)

/-- Second pure-`y` derivative of the literal real local Riesz factor. -/
def b1A2LocalRieszRealDyy (μ x y : ℝ) : ℝ :=
  -2 * (2 * Real.pi) ^ 2 * ((Real.cos (2 * Real.pi * y) ^ 2 -
      Real.sin (2 * Real.pi * y) ^ 2) * Real.sin (2 * Real.pi * x) ^ 2 /
      b1A2LocalDenominator μ x y ^ 2) +
    8 * (2 * Real.pi) ^ 2 * (Real.sin (2 * Real.pi * y) ^ 2 *
      Real.cos (2 * Real.pi * y) ^ 2 * Real.sin (2 * Real.pi * x) ^ 2 /
      b1A2LocalDenominator μ x y ^ 3)

/-- Mixed derivative of the literal real local Riesz factor. -/
def b1A2LocalRieszRealDxy (μ x y : ℝ) : ℝ :=
  4 * (2 * Real.pi) ^ 2 * (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
      Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) /
      b1A2LocalDenominator μ x y ^ 2) -
    8 * (2 * Real.pi) ^ 2 * (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
      Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
      (μ + Real.sin (2 * Real.pi * y) ^ 2) / b1A2LocalDenominator μ x y ^ 3)

/-- Complex-valued Riesz derivative tower. -/
def b1A2LocalRieszDx (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDx μ x y
def b1A2LocalRieszDy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDy μ x y
def b1A2LocalRieszDxx (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxx μ x y
def b1A2LocalRieszDyy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDyy μ x y
def b1A2LocalRieszDxy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxy μ x y

lemma hasDerivAt_b1A2LocalDenominator_x (μ x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalDenominator μ t y)
      (2 * (2 * Real.pi) * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hu := hs.pow 2
  have h := (hu.const_add μ).add_const (Real.sin (2 * Real.pi * y) ^ 2)
  unfold b1A2LocalDenominator b1A2LocalSine
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub, pow_two] at h ⊢
  ring

lemma hasDerivAt_b1A2LocalDenominator_y (μ x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalDenominator μ x t)
      (2 * (2 * Real.pi) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y)) y := by
  have hs := hasDerivAt_sin_phase_angle y
  have hu := hs.pow 2
  have h := ((hu.const_add (μ + Real.sin (2 * Real.pi * x) ^ 2)))
  unfold b1A2LocalDenominator b1A2LocalSine
  convert h using 1 <;> try rfl
  simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub, pow_two] at h ⊢
  ring

lemma hasDerivAt_b1A2LocalRieszReal_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszReal μ t y)
      (b1A2LocalRieszRealDx μ x y) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hu := hs.pow 2
  have hD := hasDerivAt_b1A2LocalDenominator_x μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h := hu.div hD hD0
  simp only [b1A2LocalRieszReal, b1A2LocalRieszRealDx, b1A2LocalDenominator,
    b1A2LocalSine] at h ⊢
  convert h using 1 <;> try rfl
  try simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
  try field_simp [hD0]
  ring

lemma hasDerivAt_b1A2LocalRieszReal_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszReal μ x t)
      (b1A2LocalRieszRealDy μ x y) y := by
  have hu : HasDerivAt (fun _ : ℝ => Real.sin (2 * Real.pi * x) ^ 2) 0 y :=
    hasDerivAt_const y _
  have hD := hasDerivAt_b1A2LocalDenominator_y μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h := hu.div hD hD0
  simp only [b1A2LocalRieszReal, b1A2LocalRieszRealDy, b1A2LocalDenominator,
    b1A2LocalSine] at h ⊢
  convert h using 1 <;> try rfl
  try simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
  try field_simp [hD0]
  ring

lemma partialX_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRiesz μ) = b1A2LocalRieszDx μ := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))]
  have h := (hasDerivAt_b1A2LocalRieszReal_x hμ x y).ofReal_comp
  exact h.deriv

lemma partialY_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LocalRiesz μ) = b1A2LocalRieszDy μ := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_b1A2LocalRiesz hμ).differentiable (by simp))]
  exact (hasDerivAt_b1A2LocalRieszReal_y hμ x y).ofReal_comp.deriv


lemma hasDerivAt_b1A2LocalRieszRealDxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDx μ t y)
      (b1A2LocalRieszRealDxx μ x y) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hc := hasDerivAt_cos_phase_angle x
  have hN : HasDerivAt (fun _ : ℝ => μ + Real.sin (2 * Real.pi * y) ^ 2) 0 x :=
    hasDerivAt_const x _
  have hD := hasDerivAt_b1A2LocalDenominator_x μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h := (((hs.mul hc).mul hN).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (2 * (2 * Real.pi))
  unfold b1A2LocalRieszRealDx b1A2LocalRieszRealDxx
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
  field_simp [hD0]
  ring

lemma hasDerivAt_b1A2LocalRieszRealDyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDy μ x t)
      (b1A2LocalRieszRealDyy μ x y) y := by
  have hs := hasDerivAt_sin_phase_angle y
  have hc := hasDerivAt_cos_phase_angle y
  have hU : HasDerivAt (fun _ : ℝ => Real.sin (2 * Real.pi * x) ^ 2) 0 y :=
    hasDerivAt_const y _
  have hD := hasDerivAt_b1A2LocalDenominator_y μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h := (((hs.mul hc).mul hU).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (-2 * (2 * Real.pi))
  unfold b1A2LocalRieszRealDy b1A2LocalRieszRealDyy
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
  field_simp [hD0]
  ring

lemma hasDerivAt_b1A2LocalRieszRealDxy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDx μ x t)
      (b1A2LocalRieszRealDxy μ x y) y := by
  have hs := hasDerivAt_sin_phase_angle y
  have hsc : HasDerivAt (fun _ : ℝ =>
      Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) 0 y :=
    hasDerivAt_const y _
  have hN := (hs.pow 2).const_add μ
  have hD := hasDerivAt_b1A2LocalDenominator_y μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h := ((hsc.mul hN).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (2 * (2 * Real.pi))
  unfold b1A2LocalRieszRealDx b1A2LocalRieszRealDxy
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.add_apply,
    pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
  field_simp [hD0]
  ring

lemma partialX_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRieszDx μ) = b1A2LocalRieszDxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact (contDiff_partialX (contDiff_b1A2LocalRiesz hμ)).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxx hμ x y).ofReal_comp.deriv

lemma partialY_b1A2LocalRieszDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LocalRieszDy μ) = b1A2LocalRieszDyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact (contDiff_partialY (contDiff_b1A2LocalRiesz hμ)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDyy hμ x y).ofReal_comp.deriv

lemma partialY_b1A2LocalRieszDx {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LocalRieszDx μ) = b1A2LocalRieszDxy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact (contDiff_partialX (contDiff_b1A2LocalRiesz hμ)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxy hμ x y).ofReal_comp.deriv

lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

lemma abs_div_sq_le_scaled_inv {a C D : ℝ} (hD : 0 < D)
    (ha : |a| ≤ C * D) : |a / D ^ 2| ≤ C / D := by
  rw [abs_div, abs_pow, abs_of_pos hD]
  calc
    |a| / D ^ 2 ≤ C * D / D ^ 2 :=
      div_le_div_of_nonneg_right ha (sq_nonneg D)
    _ = C / D := by field_simp [hD.ne']

lemma abs_div_cube_le_scaled_inv {a C D : ℝ} (hD : 0 < D)
    (ha : |a| ≤ C * D ^ 2) : |a / D ^ 3| ≤ C / D := by
  rw [abs_div, abs_pow, abs_of_pos hD]
  calc
    |a| / D ^ 3 ≤ C * D ^ 2 / D ^ 3 :=
      div_le_div_of_nonneg_right ha (by positivity)
    _ = C / D := by field_simp [hD.ne']

lemma b1A2LocalDenominator_ge_sine_sq {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    Real.sin (2 * Real.pi * x) ^ 2 ≤ b1A2LocalDenominator μ x y := by
  unfold b1A2LocalDenominator b1A2LocalSine
  nlinarith [sq_nonneg (Real.sin (2 * Real.pi * y))]

lemma b1A2LocalDenominator_ge_sine_y_sq {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    Real.sin (2 * Real.pi * y) ^ 2 ≤ b1A2LocalDenominator μ x y := by
  unfold b1A2LocalDenominator b1A2LocalSine
  nlinarith [sq_nonneg (Real.sin (2 * Real.pi * x))]

lemma b1A2LocalDenominator_ge_transverse {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    μ + Real.sin (2 * Real.pi * y) ^ 2 ≤ b1A2LocalDenominator μ x y := by
  unfold b1A2LocalDenominator b1A2LocalSine
  nlinarith [sq_nonneg (Real.sin (2 * Real.pi * x))]

lemma abs_cos_sq_sub_sin_sq_le_one (t : ℝ) :
    |Real.cos t ^ 2 - Real.sin t ^ 2| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t),
    sq_nonneg (Real.cos t)]

lemma abs_b1A2LocalRieszRealDx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszRealDx μ x y| ≤
      2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| /
        b1A2LocalDenominator μ x y := by
  let D := b1A2LocalDenominator μ x y
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  have hD : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hc : |Real.cos (2 * Real.pi * x) * N| ≤ D := by
    rw [abs_mul, abs_of_nonneg hN0]
    calc
      |Real.cos (2 * Real.pi * x)| * N ≤ 1 * N :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hN0
      _ ≤ D := by simpa using hND
  have ha : |Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) * N| ≤
      |Real.sin (2 * Real.pi * x)| * D := by
    simpa only [abs_mul, abs_of_nonneg hN0, mul_assoc] using
      mul_le_mul_of_nonneg_left hc (abs_nonneg (Real.sin (2 * Real.pi * x)))
  have hr := abs_div_sq_le_scaled_inv hD ha
  unfold b1A2LocalRieszRealDx
  change |2 * (2 * Real.pi) *
    (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) * N / D ^ 2)| ≤
      2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| / D
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (2 * Real.pi))]
  calc
    _ ≤ 2 * (2 * Real.pi) * (|Real.sin (2 * Real.pi * x)| / D) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| / D := by ring

lemma abs_b1A2LocalRieszRealDy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszRealDy μ x y| ≤
      2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| /
        b1A2LocalDenominator μ x y := by
  let D := b1A2LocalDenominator μ x y
  have hD : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hs0 : 0 ≤ Real.sin (2 * Real.pi * x) ^ 2 := sq_nonneg _
  have hsD := b1A2LocalDenominator_ge_sine_sq hμ x y
  have hc : |Real.cos (2 * Real.pi * y) * Real.sin (2 * Real.pi * x) ^ 2| ≤ D := by
    rw [abs_mul, abs_of_nonneg hs0]
    calc
      |Real.cos (2 * Real.pi * y)| * Real.sin (2 * Real.pi * x) ^ 2 ≤
          1 * Real.sin (2 * Real.pi * x) ^ 2 :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hs0
      _ ≤ D := by simpa using hsD
  have ha : |Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
      Real.sin (2 * Real.pi * x) ^ 2| ≤ |Real.sin (2 * Real.pi * y)| * D := by
    simpa only [abs_mul, abs_of_nonneg hs0, mul_assoc] using
      mul_le_mul_of_nonneg_left hc (abs_nonneg (Real.sin (2 * Real.pi * y)))
  have hr := abs_div_sq_le_scaled_inv hD ha
  unfold b1A2LocalRieszRealDy
  change |-2 * (2 * Real.pi) *
    (Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
      Real.sin (2 * Real.pi * x) ^ 2 / D ^ 2)| ≤
        2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| / D
  calc
    _ = 2 * (2 * Real.pi) *
        |Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
          Real.sin (2 * Real.pi * x) ^ 2 / D ^ 2| := by
      rw [abs_mul]
      congr 1
      simp [abs_of_pos Real.pi_pos]
    _ ≤ 2 * (2 * Real.pi) * (|Real.sin (2 * Real.pi * y)| / D) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

lemma abs_b1A2LocalRieszRealDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszRealDxx μ x y| ≤
      10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  let D := b1A2LocalDenominator μ x y
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  let B := Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2
  have hD : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hsD := b1A2LocalDenominator_ge_sine_sq hμ x y
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have ha : |B * N| ≤ (1 : ℝ) * D := by
    rw [abs_mul, abs_of_nonneg hN0, one_mul]
    calc |B| * N ≤ 1 * N := mul_le_mul_of_nonneg_right hB hN0
      _ ≤ D := by simpa using hND
  have hcN : Real.cos (2 * Real.pi * x) ^ 2 * N ≤ D := by
    calc
      Real.cos (2 * Real.pi * x) ^ 2 * N ≤ 1 * N := by
        apply mul_le_mul_of_nonneg_right _ hN0
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x),
          sq_nonneg (Real.sin (2 * Real.pi * x))]
      _ ≤ D := by simpa using hND
  have hb0 : 0 ≤ Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * N := by
    positivity
  have hb : |Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * N| ≤
      (1 : ℝ) * D ^ 2 := by
    rw [abs_of_nonneg hb0, one_mul]
    calc
      Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * N =
          Real.sin (2 * Real.pi * x) ^ 2 * (Real.cos (2 * Real.pi * x) ^ 2 * N) := by ring
      _ ≤ D * D := mul_le_mul hsD hcN (by positivity) hD.le
      _ = D ^ 2 := by ring
  have ha' := abs_div_sq_le_scaled_inv hD ha
  have hb' := abs_div_cube_le_scaled_inv hD hb
  have hcoef : 0 ≤ 2 * (2 * Real.pi) ^ 2 := by positivity
  have hcoef' : 0 ≤ 8 * (2 * Real.pi) ^ 2 := by positivity
  unfold b1A2LocalRieszRealDxx
  change |2 * (2 * Real.pi) ^ 2 * (B * N / D ^ 2) -
    8 * (2 * Real.pi) ^ 2 *
      (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * N / D ^ 3)| ≤ _
  calc
    _ ≤ |2 * (2 * Real.pi) ^ 2 * (B * N / D ^ 2)| +
        |8 * (2 * Real.pi) ^ 2 *
          (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * N / D ^ 3)| :=
      abs_sub_le_add_abs _ _
    _ ≤ 2 * (2 * Real.pi) ^ 2 * (1 / D) + 8 * (2 * Real.pi) ^ 2 * (1 / D) := by
      rw [abs_mul (2 * (2 * Real.pi) ^ 2) (B * N / D ^ 2),
        abs_mul (8 * (2 * Real.pi) ^ 2) _,
        abs_of_nonneg hcoef, abs_of_nonneg hcoef']
      exact add_le_add (mul_le_mul_of_nonneg_left ha' hcoef)
        (mul_le_mul_of_nonneg_left hb' hcoef')
    _ = 10 * (2 * Real.pi) ^ 2 / D := by ring

lemma abs_b1A2LocalRieszRealDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszRealDyy μ x y| ≤
      10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  let D := b1A2LocalDenominator μ x y
  let U := Real.sin (2 * Real.pi * x) ^ 2
  let B := Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2
  have hD : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hU0 : 0 ≤ U := sq_nonneg _
  have hUD : U ≤ D := b1A2LocalDenominator_ge_sine_sq hμ x y
  have htD := b1A2LocalDenominator_ge_sine_y_sq hμ x y
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have ha : |B * U| ≤ (1 : ℝ) * D := by
    rw [abs_mul, abs_of_nonneg hU0, one_mul]
    calc |B| * U ≤ 1 * U := mul_le_mul_of_nonneg_right hB hU0
      _ ≤ D := by simpa using hUD
  have hcU : Real.cos (2 * Real.pi * y) ^ 2 * U ≤ D := by
    calc
      Real.cos (2 * Real.pi * y) ^ 2 * U ≤ 1 * U := by
        apply mul_le_mul_of_nonneg_right _ hU0
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * y),
          sq_nonneg (Real.sin (2 * Real.pi * y))]
      _ ≤ D := by simpa using hUD
  have hb0 : 0 ≤ Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U := by
    positivity
  have hb : |Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U| ≤
      (1 : ℝ) * D ^ 2 := by
    rw [abs_of_nonneg hb0, one_mul]
    calc
      Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U =
          Real.sin (2 * Real.pi * y) ^ 2 * (Real.cos (2 * Real.pi * y) ^ 2 * U) := by ring
      _ ≤ D * D := mul_le_mul htD hcU (by positivity) hD.le
      _ = D ^ 2 := by ring
  have ha' := abs_div_sq_le_scaled_inv hD ha
  have hb' := abs_div_cube_le_scaled_inv hD hb
  have hcoef : 0 ≤ 2 * (2 * Real.pi) ^ 2 := by positivity
  have hcoef' : 0 ≤ 8 * (2 * Real.pi) ^ 2 := by positivity
  unfold b1A2LocalRieszRealDyy
  change |-2 * (2 * Real.pi) ^ 2 * (B * U / D ^ 2) +
    8 * (2 * Real.pi) ^ 2 *
      (Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U / D ^ 3)| ≤ _
  rw [show -2 * (2 * Real.pi) ^ 2 * (B * U / D ^ 2) =
    -(2 * (2 * Real.pi) ^ 2 * (B * U / D ^ 2)) by ring]
  calc
    _ ≤ |2 * (2 * Real.pi) ^ 2 * (B * U / D ^ 2)| +
        |8 * (2 * Real.pi) ^ 2 *
          (Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U / D ^ 3)| := by
      have htri := abs_add_le (-(2 * (2 * Real.pi) ^ 2 * (B * U / D ^ 2)))
        (8 * (2 * Real.pi) ^ 2 *
          (Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 * U / D ^ 3))
      rw [abs_neg] at htri
      exact htri
    _ ≤ 2 * (2 * Real.pi) ^ 2 * (1 / D) + 8 * (2 * Real.pi) ^ 2 * (1 / D) := by
      rw [abs_mul (2 * (2 * Real.pi) ^ 2) (B * U / D ^ 2),
        abs_mul (8 * (2 * Real.pi) ^ 2) _,
        abs_of_nonneg hcoef, abs_of_nonneg hcoef']
      exact add_le_add (mul_le_mul_of_nonneg_left ha' hcoef)
        (mul_le_mul_of_nonneg_left hb' hcoef')
    _ = 10 * (2 * Real.pi) ^ 2 / D := by ring

lemma abs_b1A2LocalRieszRealDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszRealDxy μ x y| ≤
      12 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  let D := b1A2LocalDenominator μ x y
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  let A := Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
    Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y)
  have hD : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hsD := b1A2LocalDenominator_ge_sine_sq hμ x y
  have htD := b1A2LocalDenominator_ge_sine_y_sq hμ x y
  have hst : |Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| ≤ D := by
    rw [abs_mul]
    nlinarith [sq_abs (Real.sin (2 * Real.pi * x)), sq_abs (Real.sin (2 * Real.pi * y)),
      sq_nonneg (|Real.sin (2 * Real.pi * x)| - |Real.sin (2 * Real.pi * y)|)]
  have hcd : |Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one (2 * Real.pi * x))
      (Real.abs_cos_le_one (2 * Real.pi * y)) (abs_nonneg _) zero_le_one
  have hA : |A| ≤ (1 : ℝ) * D := by
    rw [one_mul]
    calc
      |A| = |Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| *
          |Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)| := by
        dsimp [A]
        simp only [abs_mul]
        ring
      _ ≤ |Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)| * 1 :=
        mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
      _ ≤ D := by simpa using hst
  have hAN : |A * N| ≤ (1 : ℝ) * D ^ 2 := by
    rw [abs_mul, abs_of_nonneg hN0, one_mul]
    calc
      |A| * N ≤ D * N := mul_le_mul_of_nonneg_right (by simpa using hA) hN0
      _ ≤ D * D := mul_le_mul_of_nonneg_left hND hD.le
      _ = D ^ 2 := by ring
  have ha' := abs_div_sq_le_scaled_inv hD hA
  have hb' := abs_div_cube_le_scaled_inv hD hAN
  have hcoef : 0 ≤ 4 * (2 * Real.pi) ^ 2 := by positivity
  have hcoef' : 0 ≤ 8 * (2 * Real.pi) ^ 2 := by positivity
  unfold b1A2LocalRieszRealDxy
  change |4 * (2 * Real.pi) ^ 2 * (A / D ^ 2) -
    8 * (2 * Real.pi) ^ 2 * (A * N / D ^ 3)| ≤ _
  calc
    _ ≤ |4 * (2 * Real.pi) ^ 2 * (A / D ^ 2)| +
        |8 * (2 * Real.pi) ^ 2 * (A * N / D ^ 3)| := abs_sub_le_add_abs _ _
    _ ≤ 4 * (2 * Real.pi) ^ 2 * (1 / D) + 8 * (2 * Real.pi) ^ 2 * (1 / D) := by
      rw [abs_mul (4 * (2 * Real.pi) ^ 2) (A / D ^ 2),
        abs_mul (8 * (2 * Real.pi) ^ 2) _,
        abs_of_nonneg hcoef, abs_of_nonneg hcoef']
      exact add_le_add (mul_le_mul_of_nonneg_left ha' hcoef)
        (mul_le_mul_of_nonneg_left hb' hcoef')
    _ = 12 * (2 * Real.pi) ^ 2 / D := by ring

lemma norm_b1A2LocalRieszDx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDx μ x y‖ ≤
      2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| /
        b1A2LocalDenominator μ x y := by
  rw [b1A2LocalRieszDx, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszRealDx_le hμ x y

lemma norm_b1A2LocalRieszDy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDy μ x y‖ ≤
      2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| /
        b1A2LocalDenominator μ x y := by
  rw [b1A2LocalRieszDy, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszRealDy_le hμ x y

lemma norm_b1A2LocalRieszDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDxx μ x y‖ ≤
      10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  rw [b1A2LocalRieszDxx, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszRealDxx_le hμ x y

lemma norm_b1A2LocalRieszDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDyy μ x y‖ ≤
      10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  rw [b1A2LocalRieszDyy, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszRealDyy_le hμ x y

lemma norm_b1A2LocalRieszDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRieszDxy μ x y‖ ≤
      12 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y := by
  rw [b1A2LocalRieszDxy, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszRealDxy_le hμ x y

lemma one_half_le_cos_pi_of_core {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ))
    (hs : Real.sin (Real.pi * x) ^ 2 ≤ (3 / 16 : ℝ)) :
    (1 / 2 : ℝ) ≤ Real.cos (Real.pi * x) := by
  have harg : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hc0 : 0 ≤ Real.cos (Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi * x)
  nlinarith

lemma core_abs_le_eighth {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ))
    (hs : Real.sin (Real.pi * x) ^ 2 < (1 / 16 : ℝ)) : |x| ≤ 1 / 8 := by
  have hs0 := centered_sin_two_abs_x_le hx
  have hsquare : |Real.sin (Real.pi * x)| < 1 / 4 := by
    have hnonneg := abs_nonneg (Real.sin (Real.pi * x))
    nlinarith [sq_abs (Real.sin (Real.pi * x))]
  nlinarith

lemma core_abs_sin_two_mul {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ))
    (hs : Real.sin (Real.pi * x) ^ 2 ≤ (3 / 16 : ℝ)) :
    2 * |x| ≤ |Real.sin (2 * Real.pi * x)| := by
  have hc := one_half_le_cos_pi_of_core hx hs
  have hc0 : 0 ≤ Real.cos (Real.pi * x) := by linarith
  have hsin := centered_sin_two_abs_x_le hx
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul,
    abs_mul, abs_mul, abs_of_nonneg hc0]
  calc
    2 * |x| ≤ |Real.sin (Real.pi * x)| := hsin
    _ ≤ |Real.sin (Real.pi * x)| * (2 * Real.cos (Real.pi * x)) := by
      nlinarith [abs_nonneg (Real.sin (Real.pi * x))]
    _ = |2| * |Real.sin (Real.pi * x)| * Real.cos (Real.pi * x) := by
      norm_num
      ring

lemma b1A2LocalDenominator_core_lower {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y := by
  have hsx : Real.sin (Real.pi * x) ^ 2 ≤ 3 / 16 := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  have hsy : Real.sin (Real.pi * y) ^ 2 ≤ 3 / 16 := by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  have hx' := core_abs_sin_two_mul hx hsx
  have hy' := core_abs_sin_two_mul hy hsy
  have hxprod : 0 ≤ (|Real.sin (2 * Real.pi * x)| - 2 * |x|) *
      (|Real.sin (2 * Real.pi * x)| + 2 * |x|) :=
    mul_nonneg (sub_nonneg.mpr hx') (by positivity)
  have hyprod : 0 ≤ (|Real.sin (2 * Real.pi * y)| - 2 * |y|) *
      (|Real.sin (2 * Real.pi * y)| + 2 * |y|) :=
    mul_nonneg (sub_nonneg.mpr hy') (by positivity)
  unfold b1A2LocalDenominator b1A2LocalSine
  nlinarith [sq_abs x, sq_abs y, sq_abs (Real.sin (2 * Real.pi * x)),
    sq_abs (Real.sin (2 * Real.pi * y))]

lemma sine_sq_le_double_sine_sq_of_middle {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ))
    (hs : Real.sin (Real.pi * x) ^ 2 ≤ (3 / 16 : ℝ)) :
    Real.sin (Real.pi * x) ^ 2 ≤ Real.sin (2 * Real.pi * x) ^ 2 := by
  have hc := one_half_le_cos_pi_of_core hx hs
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  have hc2 : 1 ≤ (2 * Real.cos (Real.pi * x)) ^ 2 := by nlinarith
  calc
    Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * x) ^ 2 * 1 := by ring
    _ ≤ Real.sin (Real.pi * x) ^ 2 * (2 * Real.cos (Real.pi * x)) ^ 2 :=
      mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
    _ = (2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) ^ 2 := by ring

lemma b1A2LocalDenominator_middle_lower {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y)
    (hρhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y := by
  have hsx : Real.sin (Real.pi * x) ^ 2 ≤ 3 / 16 := by
    unfold b1A2LowCutoffRho at hρhi
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))]
  have hsy : Real.sin (Real.pi * y) ^ 2 ≤ 3 / 16 := by
    unfold b1A2LowCutoffRho at hρhi
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))]
  have hx' := sine_sq_le_double_sine_sq_of_middle hx hsx
  have hy' := sine_sq_le_double_sine_sq_of_middle hy hsy
  unfold b1A2LocalDenominator b1A2LocalSine b1A2LowCutoffRho at *
  nlinarith

lemma b1A2LowPhaseErrorDx_eq_trig (x y : ℝ) :
    b1A2LowPhaseErrorDx x y =
      -(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x) -
        (((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)) +
        Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  unfold b1A2LowPhaseErrorDx b1A2LowPhase firstFamilyB1A2Poly
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin,
    show 2 * Real.pi * (x + y) = 2 * Real.pi * x + 2 * Real.pi * y by ring]
  simp only [Real.sin_add, Real.cos_add]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma b1A2LowPhaseErrorDy_eq_trig (x y : ℝ) :
    b1A2LowPhaseErrorDy x y =
      -(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)) +
        Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ) := by
  unfold b1A2LowPhaseErrorDy
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin,
    show 2 * Real.pi * (x + y) = 2 * Real.pi * x + 2 * Real.pi * y by ring]
  simp only [Real.sin_add, Real.cos_add]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma norm_b1A2LowPhaseError_core {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖b1A2LowPhaseError x y‖ ≤ 4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2) := by
  have hx8 := core_abs_le_eighth hx (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))])
  have hy8 := core_abs_le_eighth hy (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))])
  have hax : |2 * Real.pi * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc
      2 * Real.pi * |x| ≤ 2 * Real.pi * (1 / 8) :=
        mul_le_mul_of_nonneg_left hx8 (by positivity)
      _ = Real.pi / 4 := by ring
      _ ≤ 1 := by nlinarith [Real.pi_le_four]
  have hay : |2 * Real.pi * y| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc
      2 * Real.pi * |y| ≤ 2 * Real.pi * (1 / 8) :=
        mul_le_mul_of_nonneg_left hy8 (by positivity)
      _ = Real.pi / 4 := by ring
      _ ≤ 1 := by nlinarith [Real.pi_le_four]
  have hre : |Real.cos (2 * Real.pi * x) - 1 +
      (Real.cos (2 * Real.pi * (x + y)) - 1)| ≤
      (2 * Real.pi * x) ^ 2 + (2 * Real.pi * (x + y)) ^ 2 :=
    (abs_add_le _ _).trans (add_le_add (abs_cos_sub_one_le_sq _) (abs_cos_sub_one_le_sq _))
  have him : |Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * y) - 1) +
      Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * x) - 1)| ≤
      |2 * Real.pi * x| * (2 * Real.pi * y) ^ 2 +
        |2 * Real.pi * y| * (2 * Real.pi * x) ^ 2 := by
    apply (abs_add_le _ _).trans
    apply add_le_add <;> rw [abs_mul] <;>
      exact mul_le_mul (Real.abs_sin_le_abs) (abs_cos_sub_one_le_sq _)
        (abs_nonneg _) (abs_nonneg _)
  rw [b1A2LowPhaseError_eq_trig]
  calc
    _ ≤ ‖(((Real.cos (2 * Real.pi * x) - 1) +
          (Real.cos (2 * Real.pi * (x + y)) - 1) : ℝ) : ℂ)‖ +
        ‖Complex.I *
          ((Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * y) - 1) +
            Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * x) - 1) : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = |Real.cos (2 * Real.pi * x) - 1 +
          (Real.cos (2 * Real.pi * (x + y)) - 1)| +
        |Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * y) - 1) +
          Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * x) - 1)| := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ((2 * Real.pi * x) ^ 2 + (2 * Real.pi * (x + y)) ^ 2) +
        (|2 * Real.pi * x| * (2 * Real.pi * y) ^ 2 +
          |2 * Real.pi * y| * (2 * Real.pi * x) ^ 2) := add_le_add hre him
    _ ≤ 4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2) := by
      have hcubs : |2 * Real.pi * x| * (2 * Real.pi * y) ^ 2 ≤
          (2 * Real.pi * y) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hax (sq_nonneg _)
      have hcubt : |2 * Real.pi * y| * (2 * Real.pi * x) ^ 2 ≤
          (2 * Real.pi * x) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right hay (sq_nonneg _)
      nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), Real.pi_pos]

lemma norm_b1A2LowPhaseErrorDx_core {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖b1A2LowPhaseErrorDx x y‖ ≤
      4096 * (|x| + |y|) := by
  have hx8 := core_abs_le_eighth hx (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))])
  have hy8 := core_abs_le_eighth hy (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))])
  have hcos : |Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * x)| ≤
      (2 * Real.pi * (x + y)) ^ 2 + (2 * Real.pi * x) ^ 2 := by
    calc
      _ = |(Real.cos (2 * Real.pi * (x + y)) - 1) -
          (Real.cos (2 * Real.pi * x) - 1)| := by ring_nf
      _ ≤ _ := (abs_sub_le_add_abs _ _).trans
        (add_le_add (abs_cos_sub_one_le_sq _) (abs_cos_sub_one_le_sq _))
  rw [b1A2LowPhaseErrorDx_eq_trig]
  have hθ : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ ‖(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x)‖ +
        ‖(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y))‖ +
        ‖Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * x) : ℝ) : ℂ)‖ := by
      have htri := norm_add_le
        (-(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x) -
          (((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)))
        (Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * x) : ℝ) : ℂ))
      apply htri.trans
      apply add_le_add _ (le_refl _)
      have hsub := norm_sub_le
        (-(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x))
        ((((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)))
      have hneg : -(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x) =
          -((((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * x)) := by ring
      rw [hneg, norm_neg] at hsub
      simpa only [neg_mul] using hsub
    _ = (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| +
        (2 * Real.pi) * |Real.sin (2 * Real.pi * (x + y))| +
        (2 * Real.pi) * |Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * x)| := by
      simp only [norm_mul, hθ, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ (2 * Real.pi) * |2 * Real.pi * x| +
        (2 * Real.pi) * (|2 * Real.pi * x| + |2 * Real.pi * y|) +
        (2 * Real.pi) * ((2 * Real.pi * (x + y)) ^ 2 + (2 * Real.pi * x) ^ 2) := by
      have hsum : |Real.sin (2 * Real.pi * (x + y))| ≤
          |2 * Real.pi * x| + |2 * Real.pi * y| := by
        calc
          _ ≤ |2 * Real.pi * (x + y)| := Real.abs_sin_le_abs
          _ ≤ |2 * Real.pi * x| + |2 * Real.pi * y| := by
            rw [show 2 * Real.pi * (x + y) = 2 * Real.pi * x + 2 * Real.pi * y by ring]
            exact abs_add_le _ _
      have hsinx : |Real.sin (2 * Real.pi * x)| ≤ |2 * Real.pi * x| :=
        Real.abs_sin_le_abs
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hsinx (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity)))
        (mul_le_mul_of_nonneg_left hcos (by positivity))
    _ ≤ 4096 * (|x| + |y|) := by
      have hxang : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hyang : |2 * Real.pi * y| = 2 * Real.pi * |y| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [hxang, hyang]
      have hx0 : |x| ≤ 1 := hx8.trans (by norm_num)
      have hy0 : |y| ≤ 1 := hy8.trans (by norm_num)
      have hsqx : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]
      have hsqy : y ^ 2 ≤ |y| := by nlinarith [abs_nonneg y, sq_abs y]
      have hS : 0 ≤ |x| + |y| := by positivity
      have hq : x ^ 2 + y ^ 2 ≤ |x| + |y| := add_le_add hsqx hsqy
      have hxy : (x + y) ^ 2 ≤ 2 * (|x| + |y|) := by
        nlinarith [sq_nonneg (x - y), hq]
      have hfirst : 2 * |x| + |y| ≤ 2 * (|x| + |y|) := by
        nlinarith [abs_nonneg x]
      have hthird : (x + y) ^ 2 + x ^ 2 ≤ 3 * (|x| + |y|) := by
        nlinarith [hxy, hq, hsqx]
      have hthirdY : (x + y) ^ 2 + y ^ 2 ≤ 3 * (|x| + |y|) := by
        nlinarith [hxy, hq, hsqy]
      have hθ8 : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_le_four]
      have hθ2 : (2 * Real.pi) ^ 2 ≤ 64 := by
        have hp := mul_nonneg (sub_nonneg.mpr hθ8)
          (show 0 ≤ 8 + 2 * Real.pi by positivity)
        nlinarith
      have hθ3 : (2 * Real.pi) ^ 3 ≤ 512 := by
        calc
          (2 * Real.pi) ^ 3 = (2 * Real.pi) ^ 2 * (2 * Real.pi) := by ring
          _ ≤ 64 * 8 := mul_le_mul hθ2 hθ8 (by positivity) (by norm_num)
          _ = 512 := by norm_num
      calc
        _ = (2 * Real.pi) ^ 2 * (2 * |x| + |y|) +
            (2 * Real.pi) ^ 3 * ((x + y) ^ 2 + x ^ 2) := by ring
        _ ≤ 64 * (2 * (|x| + |y|)) + 512 * (3 * (|x| + |y|)) := by
          exact add_le_add (mul_le_mul hθ2 hfirst (by positivity) (by norm_num))
            (mul_le_mul hθ3 hthird (by positivity) (by norm_num))
        _ ≤ 4096 * (|x| + |y|) := by nlinarith

lemma norm_b1A2LowPhaseErrorDy_core {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖b1A2LowPhaseErrorDy x y‖ ≤
      4096 * (|x| + |y|) := by
  have hx8 := core_abs_le_eighth hx (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * y))])
  have hy8 := core_abs_le_eighth hy (by
    unfold b1A2LowCutoffRho at hρ
    nlinarith [sq_nonneg (Real.sin (Real.pi * x))])
  have hcos : |Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * y)| ≤
      (2 * Real.pi * (x + y)) ^ 2 + (2 * Real.pi * y) ^ 2 := by
    calc
      _ = |(Real.cos (2 * Real.pi * (x + y)) - 1) -
          (Real.cos (2 * Real.pi * y) - 1)| := by ring_nf
      _ ≤ _ := (abs_sub_le_add_abs _ _).trans
        (add_le_add (abs_cos_sub_one_le_sq _) (abs_cos_sub_one_le_sq _))
  rw [b1A2LowPhaseErrorDy_eq_trig]
  have hθ : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ ‖(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y))‖ +
        ‖Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
          ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ)‖ :=
      by
        have htri := norm_add_le
          (-(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)))
          (Complex.I * (((2 * Real.pi) : ℝ) : ℂ) *
            ((Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ))
        have hneg : -(((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y)) =
            -((((2 * Real.pi) : ℝ) : ℂ) * Real.sin (2 * Real.pi * (x + y))) := by ring
        rw [hneg, norm_neg] at htri
        simpa only [neg_mul] using htri
    _ = (2 * Real.pi) * |Real.sin (2 * Real.pi * (x + y))| +
        (2 * Real.pi) * |Real.cos (2 * Real.pi * (x + y)) - Real.cos (2 * Real.pi * y)| := by
      simp only [norm_mul, hθ, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ (2 * Real.pi) * (|2 * Real.pi * x| + |2 * Real.pi * y|) +
        (2 * Real.pi) * ((2 * Real.pi * (x + y)) ^ 2 + (2 * Real.pi * y) ^ 2) := by
      have hsum : |Real.sin (2 * Real.pi * (x + y))| ≤
          |2 * Real.pi * x| + |2 * Real.pi * y| := by
        calc
          _ ≤ |2 * Real.pi * (x + y)| := Real.abs_sin_le_abs
          _ ≤ |2 * Real.pi * x| + |2 * Real.pi * y| := by
            rw [show 2 * Real.pi * (x + y) = 2 * Real.pi * x + 2 * Real.pi * y by ring]
            exact abs_add_le _ _
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hcos (by positivity))
    _ ≤ 4096 * (|x| + |y|) := by
      have hxang : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hyang : |2 * Real.pi * y| = 2 * Real.pi * |y| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [hxang, hyang]
      have hx0 : |x| ≤ 1 := hx8.trans (by norm_num)
      have hy0 : |y| ≤ 1 := hy8.trans (by norm_num)
      have hsqx : x ^ 2 ≤ |x| := by nlinarith [abs_nonneg x, sq_abs x]
      have hsqy : y ^ 2 ≤ |y| := by nlinarith [abs_nonneg y, sq_abs y]
      have hS : 0 ≤ |x| + |y| := by positivity
      have hq : x ^ 2 + y ^ 2 ≤ |x| + |y| := add_le_add hsqx hsqy
      have hxy : (x + y) ^ 2 ≤ 2 * (|x| + |y|) := by
        nlinarith [sq_nonneg (x - y), hq]
      have hfirst : 2 * |x| + |y| ≤ 2 * (|x| + |y|) := by
        nlinarith [abs_nonneg x]
      have hthird : (x + y) ^ 2 + x ^ 2 ≤ 3 * (|x| + |y|) := by
        nlinarith [hxy, hq, hsqx]
      have hthirdY : (x + y) ^ 2 + y ^ 2 ≤ 3 * (|x| + |y|) := by
        nlinarith [hxy, hq, hsqy]
      have hθ8 : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_le_four]
      have hθ2 : (2 * Real.pi) ^ 2 ≤ 64 := by
        have hp := mul_nonneg (sub_nonneg.mpr hθ8)
          (show 0 ≤ 8 + 2 * Real.pi by positivity)
        nlinarith
      have hθ3 : (2 * Real.pi) ^ 3 ≤ 512 := by
        calc
          (2 * Real.pi) ^ 3 = (2 * Real.pi) ^ 2 * (2 * Real.pi) := by ring
          _ ≤ 64 * 8 := mul_le_mul hθ2 hθ8 (by positivity) (by norm_num)
          _ = 512 := by norm_num
      calc
        _ = (2 * Real.pi) ^ 2 * (|x| + |y|) +
            (2 * Real.pi) ^ 3 * ((x + y) ^ 2 + y ^ 2) := by ring
        _ ≤ 64 * (2 * (|x| + |y|)) + 512 * (3 * (|x| + |y|)) := by
          exact add_le_add (mul_le_mul hθ2 (show |x| + |y| ≤ 2 * (|x| + |y|) by
              nlinarith [hS]) (by positivity) (by norm_num))
            (mul_le_mul hθ3 hthirdY (by positivity) (by norm_num))
        _ ≤ 4096 * (|x| + |y|) := by nlinarith

lemma norm_b1A2LowPhaseErrorDxx_le (x y : ℝ) :
    ‖b1A2LowPhaseErrorDxx x y‖ ≤ 4 * (2 * Real.pi) ^ 2 := by
  have hp : ‖b1A2LowPhase x y‖ ≤ 2 := norm_firstFamilyB1A2Poly_le _ _
  have hs : ‖(Real.sin (2 * Real.pi * x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hθ : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  unfold b1A2LowPhaseErrorDxx
  calc
    _ ≤ ‖-(((2 * Real.pi) : ℝ) : ℂ) ^ 2 * b1A2LowPhase x y‖ +
        ‖2 * Complex.I * (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * Real.sin (2 * Real.pi * x)‖ :=
      norm_add_le _ _
    _ ≤ 2 * (2 * Real.pi) ^ 2 + 2 * (2 * Real.pi) ^ 2 := by
      simp only [norm_neg, norm_mul, norm_pow, hθ, norm_ofNat, Complex.norm_I, one_mul]
      have hθn : 0 ≤ 2 * Real.pi := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ (2 * Real.pi) ^ 2 by positivity),
        mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (2 * Real.pi) ^ 2 by positivity)]
    _ = 4 * (2 * Real.pi) ^ 2 := by ring

lemma norm_b1A2LowPhaseErrorDyy_le (x y : ℝ) :
    ‖b1A2LowPhaseErrorDyy x y‖ ≤ 4 * (2 * Real.pi) ^ 2 := by
  have hθ : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hu : ‖unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y)‖ = 1 := by
    simp [norm_mul, norm_unitExp]
  have hs : ‖(Real.sin (2 * Real.pi * y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  unfold b1A2LowPhaseErrorDyy
  calc
    _ ≤ ‖-(((2 * Real.pi) : ℝ) : ℂ) ^ 2 *
          (unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y))‖ +
        ‖Complex.I * (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * Real.sin (2 * Real.pi * y)‖ :=
      norm_add_le _ _
    _ ≤ 2 * (2 * Real.pi) ^ 2 := by
      simp only [norm_neg, norm_mul, norm_pow, hθ, hu, Complex.norm_I, one_mul]
      nlinarith [sq_nonneg (2 * Real.pi),
        mul_le_mul_of_nonneg_left hs (show 0 ≤ (2 * Real.pi) ^ 2 by positivity)]
    _ ≤ 4 * (2 * Real.pi) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi)]

lemma norm_b1A2LowPhaseErrorDxy_le (x y : ℝ) :
    ‖b1A2LowPhaseErrorDxy x y‖ ≤ 4 * (2 * Real.pi) ^ 2 := by
  have hθ : ‖(((2 * Real.pi) : ℝ) : ℂ)‖ = 2 * Real.pi := by
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hu : ‖unitExp (2 * Real.pi * x) * unitExp (2 * Real.pi * y)‖ = 1 := by
    simp [norm_mul, norm_unitExp]
  unfold b1A2LowPhaseErrorDxy
  simp only [norm_mul, norm_neg, norm_pow, hθ, hu, mul_one]
  nlinarith [sq_nonneg (2 * Real.pi), Real.pi_pos]

lemma partialXX_mul_phase {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (partialX (fun x y => f x y * g x y)) = fun x y =>
      partialX (partialX f) x y * g x y + 2 * partialX f x y * partialX g x y +
        f x y * partialX (partialX g) x y := by
  have hx := contDiff_partialX hf
  have hfx := contDiff_partialX hf
  have hgx := contDiff_partialX hg
  rw [partialX_mul_high hf hg]
  rw [partialX_add_high
    (f := fun x y => partialX f x y * g x y) (g := fun x y => f x y * partialX g x y)
    (hx.mul hg) (hf.mul hgx),
    partialX_mul_high hx hg, partialX_mul_high hf hgx]
  funext x y
  ring

lemma partialYY_mul_phase {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialY (fun x y => f x y * g x y)) = fun x y =>
      partialY (partialY f) x y * g x y + 2 * partialY f x y * partialY g x y +
        f x y * partialY (partialY g) x y := by
  have hy := contDiff_partialY hf
  have hgy := contDiff_partialY hg
  rw [partialY_mul_high hf hg]
  rw [partialY_add_high
    (f := fun x y => partialY f x y * g x y) (g := fun x y => f x y * partialY g x y)
    (hy.mul hg) (hf.mul hgy),
    partialY_mul_high hy hg, partialY_mul_high hf hgy]
  funext x y
  ring

lemma partialYX_mul_phase {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (partialX (fun x y => f x y * g x y)) = fun x y =>
      partialY (partialX f) x y * g x y + partialX f x y * partialY g x y +
        partialY f x y * partialX g x y + f x y * partialY (partialX g) x y := by
  have hx := contDiff_partialX hf
  have hy := contDiff_partialY hf
  have hgx := contDiff_partialX hg
  rw [partialX_mul_high hf hg]
  rw [partialY_add_high
    (f := fun x y => partialX f x y * g x y) (g := fun x y => f x y * partialX g x y)
    (hx.mul hg) (hf.mul hgx),
    partialY_mul_high hx hg, partialY_mul_high hf hgx]
  funext x y
  ring

/-- Fixed second derivative data of the mass-independent cutoff/phase factor. -/
lemma exists_b1A2LowPhaseCutoff_secondOrder_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x y, ‖b1A2LowPhaseCutoffError x y‖ ≤ K) ∧
      (∀ x y, ‖partialX b1A2LowPhaseCutoffError x y‖ ≤ K) ∧
      (∀ x y, ‖partialY b1A2LowPhaseCutoffError x y‖ ≤ K) ∧
      (∀ x y, ‖partialX (partialX b1A2LowPhaseCutoffError) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialY b1A2LowPhaseCutoffError) x y‖ ≤ K) ∧
      (∀ x y, ‖partialY (partialX b1A2LowPhaseCutoffError) x y‖ ≤ K) := by
  let A := b1A2LowPhaseCutoffError
  have hc := contDiff_b1A2LowPhaseCutoffError
  have hdata := periodicMixedSecondOrder_of_contDiff hc
    periodic_x_b1A2LowPhaseCutoffError periodic_y_b1A2LowPhaseCutoffError
  obtain ⟨C0, h00, h0⟩ := exists_norm_bound_of_continuous_of_periodic_two
    hc.continuous hdata.periodic_x_m hdata.periodic_y_m
  obtain ⟨Cx, hx0, hx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX hc).continuous hdata.periodic_x_mx hdata.periodic_y_mx
  obtain ⟨Cy, hy0, hy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY hc).continuous
    (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m)
    hdata.periodic_y_my
  obtain ⟨Cxx, hxx0, hxx⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialX (contDiff_partialX hc)).continuous hdata.periodic_x_mx2
    (periodicY_partialX ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_y_mx)
  obtain ⟨Cyy, hyy0, hyy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialY hc)).continuous
    (periodicX_partialY ((contDiff_partialY hc).differentiable (by simp))
      (periodicX_partialY (hc.differentiable (by simp)) hdata.periodic_x_m))
    (periodicY_partialY ((contDiff_partialY hc).differentiable (by simp))
      hdata.periodic_y_my)
  obtain ⟨Cxy, hxy0, hxy⟩ := exists_norm_bound_of_continuous_of_periodic_two
    (contDiff_partialY (contDiff_partialX hc)).continuous
    (periodicX_partialY ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_x_mx)
    (periodicY_partialY ((contDiff_partialX hc).differentiable (by simp))
      hdata.periodic_y_mx)
  refine ⟨C0 + Cx + Cy + Cxx + Cyy + Cxy, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y => (h0 x y).trans (by linarith)
  · exact fun x y => (hx x y).trans (by linarith)
  · exact fun x y => (hy x y).trans (by linarith)
  · exact fun x y => (hxx x y).trans (by linarith)
  · exact fun x y => (hyy x y).trans (by linarith)
  · exact fun x y => (hxy x y).trans (by linarith)

noncomputable def b1A2LowPhaseCutoffSecondOrderBound : ℝ :=
  Classical.choose exists_b1A2LowPhaseCutoff_secondOrder_bound

lemma b1A2LowPhaseCutoffSecondOrderBound_nonneg :
    0 ≤ b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).1

lemma norm_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖b1A2LowPhaseCutoffError x y‖ ≤ b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.1 x y
lemma norm_partialX_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖partialX b1A2LowPhaseCutoffError x y‖ ≤ b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.2.1 x y
lemma norm_partialY_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖partialY b1A2LowPhaseCutoffError x y‖ ≤ b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.2.2.1 x y
lemma norm_partialXX_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖partialX (partialX b1A2LowPhaseCutoffError) x y‖ ≤
      b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.2.2.2.1 x y
lemma norm_partialYY_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖partialY (partialY b1A2LowPhaseCutoffError) x y‖ ≤
      b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.2.2.2.2.1 x y
lemma norm_partialXY_b1A2LowPhaseCutoffError_le (x y : ℝ) :
    ‖partialY (partialX b1A2LowPhaseCutoffError) x y‖ ≤
      b1A2LowPhaseCutoffSecondOrderBound :=
  (Classical.choose_spec exists_b1A2LowPhaseCutoff_secondOrder_bound).2.2.2.2.2.2 x y

lemma norm_b1A2LocalRiesz_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRiesz μ x y‖ ≤ 1 := by
  rw [b1A2LocalRiesz, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszReal_le_one hμ x y

lemma norm_b1A2LocalRieszDx_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDx μ x y‖ ≤ 32 * (2 * Real.pi) := by
  have hp := b1A2LocalDenominator_pos hμ x y
  calc
    _ ≤ 2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| /
        b1A2LocalDenominator μ x y := norm_b1A2LocalRieszDx_le hμ x y
    _ ≤ (2 * (2 * Real.pi)) / b1A2LocalDenominator μ x y := by
      apply div_le_div_of_nonneg_right _ hp.le
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * x))
        (show 0 ≤ 2 * (2 * Real.pi) by positivity)
    _ ≤ (2 * (2 * Real.pi)) / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD
    _ = 32 * (2 * Real.pi) := by ring

lemma norm_b1A2LocalRieszDy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDy μ x y‖ ≤ 32 * (2 * Real.pi) := by
  have hp := b1A2LocalDenominator_pos hμ x y
  calc
    _ ≤ 2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| /
        b1A2LocalDenominator μ x y := norm_b1A2LocalRieszDy_le hμ x y
    _ ≤ (2 * (2 * Real.pi)) / b1A2LocalDenominator μ x y := by
      apply div_le_div_of_nonneg_right _ hp.le
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * y))
        (show 0 ≤ 2 * (2 * Real.pi) by positivity)
    _ ≤ (2 * (2 * Real.pi)) / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD
    _ = 32 * (2 * Real.pi) := by ring

lemma norm_b1A2LocalRieszDxx_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDxx μ x y‖ ≤ 160 * (2 * Real.pi) ^ 2 := by
  calc
    _ ≤ 10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y :=
      norm_b1A2LocalRieszDxx_le hμ x y
    _ ≤ 10 * (2 * Real.pi) ^ 2 / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD
    _ = 160 * (2 * Real.pi) ^ 2 := by ring

lemma norm_b1A2LocalRieszDyy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDyy μ x y‖ ≤ 160 * (2 * Real.pi) ^ 2 := by
  calc
    _ ≤ 10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y :=
      norm_b1A2LocalRieszDyy_le hμ x y
    _ ≤ 10 * (2 * Real.pi) ^ 2 / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD
    _ = 160 * (2 * Real.pi) ^ 2 := by ring

lemma norm_b1A2LocalRieszDxy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : (1 / 16 : ℝ) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LocalRieszDxy μ x y‖ ≤ 192 * (2 * Real.pi) ^ 2 := by
  calc
    _ ≤ 12 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y :=
      norm_b1A2LocalRieszDxy_le hμ x y
    _ ≤ 12 * (2 * Real.pi) ^ 2 / (1 / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hD
    _ = 192 * (2 * Real.pi) ^ 2 := by ring

noncomputable def b1A2LowPhaseTransitionSecondBound : ℝ :=
  b1A2LowPhaseCutoffSecondOrderBound *
    (1 + 2 * (32 * (2 * Real.pi)) + 192 * (2 * Real.pi) ^ 2)

lemma b1A2LowPhaseTransitionSecondBound_nonneg :
    0 ≤ b1A2LowPhaseTransitionSecondBound := by
  unfold b1A2LowPhaseTransitionSecondBound
  have hK := b1A2LowPhaseCutoffSecondOrderBound_nonneg
  positivity

lemma partialX_congr_phase {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (x, y)] Function.uncurry g) :
    partialX f x y = partialX g x y := by
  unfold partialX
  rw [h.fderiv_eq]

lemma partialY_congr_phase {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (x, y)] Function.uncurry g) :
    partialY f x y = partialY g x y := by
  unfold partialY
  rw [h.fderiv_eq]

lemma partialX_zero_congr_phase {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (x, y)] 0) : partialX f x y = 0 := by
  unfold partialX
  rw [h.fderiv_eq]
  simp [Function.uncurry]

lemma partialY_zero_congr_phase {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (h : Function.uncurry f =ᶠ[𝓝 (x, y)] 0) : partialY f x y = 0 := by
  unfold partialY
  rw [h.fderiv_eq]
  simp [Function.uncurry]

lemma b1A2LowPhaseCutoffError_eq_of_core {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b1A2LowPhaseCutoffError x y = b1A2LowPhaseError x y := by
  unfold b1A2LowPhaseCutoffError b1A2LowCutoff
  rw [b1A2LowCutoffReal_eq_one hρ.le]
  simp

lemma b1A2LowPhaseCutoffError_derivatives_core {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    b1A2LowPhaseCutoffError x y = b1A2LowPhaseError x y ∧
    partialX b1A2LowPhaseCutoffError x y = b1A2LowPhaseErrorDx x y ∧
    partialY b1A2LowPhaseCutoffError x y = b1A2LowPhaseErrorDy x y ∧
    partialX (partialX b1A2LowPhaseCutoffError) x y = b1A2LowPhaseErrorDxx x y ∧
    partialY (partialY b1A2LowPhaseCutoffError) x y = b1A2LowPhaseErrorDyy x y ∧
    partialY (partialX b1A2LowPhaseCutoffError) x y = b1A2LowPhaseErrorDxy x y := by
  have hopen : IsOpen {p : ℝ × ℝ | b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt contDiff_b1A2LowCutoffRho.continuous continuous_const
  have heq (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry b1A2LowPhaseCutoffError =ᶠ[𝓝 (u, v)]
        Function.uncurry b1A2LowPhaseError := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    exact b1A2LowPhaseCutoffError_eq_of_core hp
  have hxev : Function.uncurry (partialX b1A2LowPhaseCutoffError) =ᶠ[𝓝 (x, y)]
      Function.uncurry (partialX b1A2LowPhaseError) := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_congr_phase (heq p.1 p.2 hp)
  have hyev : Function.uncurry (partialY b1A2LowPhaseCutoffError) =ᶠ[𝓝 (x, y)]
      Function.uncurry (partialY b1A2LowPhaseError) := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialY_congr_phase (heq p.1 p.2 hp)
  have hx := partialX_congr_phase (heq x y hρ)
  have hy := partialY_congr_phase (heq x y hρ)
  have hxx := partialX_congr_phase hxev
  have hyy := partialY_congr_phase hyev
  have hxy := partialY_congr_phase hxev
  rw [partialX_b1A2LowPhaseError] at hx
  rw [partialY_b1A2LowPhaseError] at hy
  rw [partialX_b1A2LowPhaseError, partialX_b1A2LowPhaseErrorDx] at hxx
  rw [partialY_b1A2LowPhaseError, partialY_b1A2LowPhaseErrorDy] at hyy
  rw [partialX_b1A2LowPhaseError, partialY_b1A2LowPhaseErrorDx] at hxy
  exact ⟨b1A2LowPhaseCutoffError_eq_of_core hρ, hx, hy, hxx, hyy, hxy⟩

lemma quadratic_div_b1A2LocalDenominator_core_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y ≤ 1 / 4 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  apply (div_le_iff₀ hp).2
  nlinarith [sq_nonneg x, sq_nonneg y]

lemma phaseDx_mul_b1A2LocalRieszDx_core {μ : ℝ} (hμ : 0 < μ)
    {f : ℂ} {x y : ℝ} (hf : ‖f‖ ≤ 4096 * (|x| + |y|))
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    ‖f‖ * ‖b1A2LocalRieszDx μ x y‖ ≤ 4096 * (2 * Real.pi) ^ 2 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hxS : |x| * (|x| + |y|) ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      sq_nonneg (|x| - |y|)]
  have hs : |Real.sin (2 * Real.pi * x)| ≤ (2 * Real.pi) * |x| := by
    calc
      _ ≤ |2 * Real.pi * x| := Real.abs_sin_le_abs
      _ = (2 * Real.pi) * |x| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (4096 * (|x| + |y|)) *
        (2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * x)| /
          b1A2LocalDenominator μ x y) :=
      mul_le_mul hf (norm_b1A2LocalRieszDx_le hμ x y) (norm_nonneg _) (by positivity)
    _ ≤ (4096 * (|x| + |y|)) *
        (2 * (2 * Real.pi) * ((2 * Real.pi) * |x|) /
          b1A2LocalDenominator μ x y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hp.le
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8192 * (2 * Real.pi) ^ 2 *
        ((|x| * (|x| + |y|)) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 8192 * (2 * Real.pi) ^ 2 *
        ((2 * (x ^ 2 + y ^ 2)) / b1A2LocalDenominator μ x y) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hxS hp.le) (by positivity)
    _ = 16384 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 16384 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 4096 * (2 * Real.pi) ^ 2 := by ring

lemma phaseDy_mul_b1A2LocalRieszDy_core {μ : ℝ} (hμ : 0 < μ)
    {f : ℂ} {x y : ℝ} (hf : ‖f‖ ≤ 4096 * (|x| + |y|))
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    ‖f‖ * ‖b1A2LocalRieszDy μ x y‖ ≤ 4096 * (2 * Real.pi) ^ 2 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hyS : |y| * (|x| + |y|) ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
      sq_nonneg (|x| - |y|)]
  have hs : |Real.sin (2 * Real.pi * y)| ≤ (2 * Real.pi) * |y| := by
    calc
      _ ≤ |2 * Real.pi * y| := Real.abs_sin_le_abs
      _ = (2 * Real.pi) * |y| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (4096 * (|x| + |y|)) *
        (2 * (2 * Real.pi) * |Real.sin (2 * Real.pi * y)| /
          b1A2LocalDenominator μ x y) :=
      mul_le_mul hf (norm_b1A2LocalRieszDy_le hμ x y) (norm_nonneg _) (by positivity)
    _ ≤ (4096 * (|x| + |y|)) *
        (2 * (2 * Real.pi) * ((2 * Real.pi) * |y|) /
          b1A2LocalDenominator μ x y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hp.le
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8192 * (2 * Real.pi) ^ 2 *
        ((|y| * (|x| + |y|)) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 8192 * (2 * Real.pi) ^ 2 *
        ((2 * (x ^ 2 + y ^ 2)) / b1A2LocalDenominator μ x y) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hyS hp.le) (by positivity)
    _ = 16384 * (2 * Real.pi) ^ 2 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 16384 * (2 * Real.pi) ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 4096 * (2 * Real.pi) ^ 2 := by ring

lemma phaseError_mul_b1A2LocalRieszDxx_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hN : ‖b1A2LowPhaseError x y‖ ≤ 4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2))
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDxx μ x y‖ ≤
      10 * (2 * Real.pi) ^ 4 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2)) *
        (10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y) :=
      mul_le_mul hN (norm_b1A2LocalRieszDxx_le hμ x y) (norm_nonneg _) (by positivity)
    _ = 40 * (2 * Real.pi) ^ 4 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 40 * (2 * Real.pi) ^ 4 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 10 * (2 * Real.pi) ^ 4 := by ring

lemma phaseError_mul_b1A2LocalRieszDyy_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hN : ‖b1A2LowPhaseError x y‖ ≤ 4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2))
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDyy μ x y‖ ≤
      10 * (2 * Real.pi) ^ 4 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2)) *
        (10 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y) :=
      mul_le_mul hN (norm_b1A2LocalRieszDyy_le hμ x y) (norm_nonneg _) (by positivity)
    _ = 40 * (2 * Real.pi) ^ 4 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 40 * (2 * Real.pi) ^ 4 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 10 * (2 * Real.pi) ^ 4 := by ring

lemma phaseError_mul_b1A2LocalRieszDxy_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hN : ‖b1A2LowPhaseError x y‖ ≤ 4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2))
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDxy μ x y‖ ≤
      12 * (2 * Real.pi) ^ 4 := by
  have hp := b1A2LocalDenominator_pos hμ x y
  have hq := quadratic_div_b1A2LocalDenominator_core_le hμ hD
  calc
    _ ≤ (4 * (2 * Real.pi) ^ 2 * (x ^ 2 + y ^ 2)) *
        (12 * (2 * Real.pi) ^ 2 / b1A2LocalDenominator μ x y) :=
      mul_le_mul hN (norm_b1A2LocalRieszDxy_le hμ x y) (norm_nonneg _) (by positivity)
    _ = 48 * (2 * Real.pi) ^ 4 *
        ((x ^ 2 + y ^ 2) / b1A2LocalDenominator μ x y) := by ring
    _ ≤ 48 * (2 * Real.pi) ^ 4 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 12 * (2 * Real.pi) ^ 4 := by ring

noncomputable def b1A2LowPhaseCoreSecondBound : ℝ := 16384 * (2 * Real.pi) ^ 4

lemma b1A2LowPhaseCoreSecondBound_nonneg : 0 ≤ b1A2LowPhaseCoreSecondBound := by
  unfold b1A2LowPhaseCoreSecondBound
  positivity

lemma two_pi_sq_le_fourth : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 4 := by
  have ht : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hp := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ (2 * Real.pi) ^ 2 + 1 by positivity)
  nlinarith

lemma norm_phase_three_products_le {a b c d g h : ℂ} :
    ‖a * b + 2 * c * d + g * h‖ ≤
      ‖a‖ * ‖b‖ + 2 * (‖c‖ * ‖d‖) + ‖g‖ * ‖h‖ := by
  calc
    _ ≤ ‖a * b + 2 * c * d‖ + ‖g * h‖ := norm_add_le _ _
    _ ≤ (‖a * b‖ + ‖2 * c * d‖) + ‖g * h‖ :=
      add_le_add (norm_add_le _ _) (le_refl _)
    _ = ‖a‖ * ‖b‖ + 2 * (‖c‖ * ‖d‖) + ‖g‖ * ‖h‖ := by
      simp only [norm_mul, norm_ofNat]
      ring

lemma norm_phase_four_products_le {a b c d e f g h : ℂ} :
    ‖a * b + c * d + e * f + g * h‖ ≤
      ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ + ‖e‖ * ‖f‖ + ‖g‖ * ‖h‖ := by
  calc
    _ ≤ ‖a * b + c * d + e * f‖ + ‖g * h‖ := norm_add_le _ _
    _ ≤ (‖a * b + c * d‖ + ‖e * f‖) + ‖g * h‖ :=
      add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ ((‖a * b‖ + ‖c * d‖) + ‖e * f‖) + ‖g * h‖ :=
      add_le_add (add_le_add (norm_add_le _ _) (le_refl _)) (le_refl _)
    _ = ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ + ‖e‖ * ‖f‖ + ‖g‖ * ‖h‖ := by
      simp only [norm_mul]

lemma norm_b1A2LowPhaseRemainderDxx_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖partialX (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤ b1A2LowPhaseCoreSecondBound := by
  obtain ⟨hA, hAx, hAy, hAxx, hAyy, hAxy⟩ := b1A2LowPhaseCutoffError_derivatives_core hρ
  have hD := b1A2LocalDenominator_core_lower hμ hx hy hρ
  have hN := norm_b1A2LowPhaseError_core hx hy hρ
  have hcross := phaseDx_mul_b1A2LocalRieszDx_core hμ
    (norm_b1A2LowPhaseErrorDx_core hx hy hρ) hD
  have hlast := phaseError_mul_b1A2LocalRieszDxx_core hμ hN hD
  have hfirst : ‖b1A2LowPhaseErrorDxx x y‖ * ‖b1A2LocalRiesz μ x y‖ ≤
      4 * (2 * Real.pi) ^ 2 := by
    calc
      _ ≤ 4 * (2 * Real.pi) ^ 2 * 1 := mul_le_mul (norm_b1A2LowPhaseErrorDxx_le x y)
        (norm_b1A2LocalRiesz_le_one hμ x y) (norm_nonneg _) (by positivity)
      _ = 4 * (2 * Real.pi) ^ 2 := by ring
  change ‖partialX (partialX (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialXX_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    hAxx, hA, hAx, partialX_b1A2LocalRieszDx hμ, partialX_b1A2LocalRiesz hμ]
  calc
    _ ≤ ‖b1A2LowPhaseErrorDxx x y‖ * ‖b1A2LocalRiesz μ x y‖ +
        2 * (‖b1A2LowPhaseErrorDx x y‖ * ‖b1A2LocalRieszDx μ x y‖) +
        ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDxx μ x y‖ :=
      norm_phase_three_products_le
    _ ≤ 4 * (2 * Real.pi) ^ 2 + 2 * (4096 * (2 * Real.pi) ^ 2) +
        10 * (2 * Real.pi) ^ 4 := by gcongr
    _ ≤ b1A2LowPhaseCoreSecondBound := by
      unfold b1A2LowPhaseCoreSecondBound
      nlinarith [two_pi_sq_le_fourth]

lemma norm_b1A2LowPhaseRemainderDyy_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖partialY (partialY (b1A2LowPhaseRemainder μ)) x y‖ ≤ b1A2LowPhaseCoreSecondBound := by
  obtain ⟨hA, hAx, hAy, hAxx, hAyy, hAxy⟩ := b1A2LowPhaseCutoffError_derivatives_core hρ
  have hD := b1A2LocalDenominator_core_lower hμ hx hy hρ
  have hN := norm_b1A2LowPhaseError_core hx hy hρ
  have hcross := phaseDy_mul_b1A2LocalRieszDy_core hμ
    (norm_b1A2LowPhaseErrorDy_core hx hy hρ) hD
  have hlast := phaseError_mul_b1A2LocalRieszDyy_core hμ hN hD
  have hfirst : ‖b1A2LowPhaseErrorDyy x y‖ * ‖b1A2LocalRiesz μ x y‖ ≤
      4 * (2 * Real.pi) ^ 2 := by
    calc
      _ ≤ 4 * (2 * Real.pi) ^ 2 * 1 := mul_le_mul (norm_b1A2LowPhaseErrorDyy_le x y)
        (norm_b1A2LocalRiesz_le_one hμ x y) (norm_nonneg _) (by positivity)
      _ = 4 * (2 * Real.pi) ^ 2 := by ring
  change ‖partialY (partialY (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialYY_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    hAyy, hA, hAy, partialY_b1A2LocalRieszDy hμ, partialY_b1A2LocalRiesz hμ]
  calc
    _ ≤ ‖b1A2LowPhaseErrorDyy x y‖ * ‖b1A2LocalRiesz μ x y‖ +
        2 * (‖b1A2LowPhaseErrorDy x y‖ * ‖b1A2LocalRieszDy μ x y‖) +
        ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDyy μ x y‖ :=
      norm_phase_three_products_le
    _ ≤ 4 * (2 * Real.pi) ^ 2 + 2 * (4096 * (2 * Real.pi) ^ 2) +
        10 * (2 * Real.pi) ^ 4 := by
      gcongr
    _ ≤ b1A2LowPhaseCoreSecondBound := by
      unfold b1A2LowPhaseCoreSecondBound
      nlinarith [two_pi_sq_le_fourth]

lemma norm_b1A2LowPhaseRemainderDxy_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    ‖partialY (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤ b1A2LowPhaseCoreSecondBound := by
  obtain ⟨hA, hAx, hAy, hAxx, hAyy, hAxy⟩ := b1A2LowPhaseCutoffError_derivatives_core hρ
  have hD := b1A2LocalDenominator_core_lower hμ hx hy hρ
  have hN := norm_b1A2LowPhaseError_core hx hy hρ
  have hcrossX := phaseDy_mul_b1A2LocalRieszDy_core hμ
    (norm_b1A2LowPhaseErrorDx_core hx hy hρ) hD
  have hcrossY := phaseDx_mul_b1A2LocalRieszDx_core hμ
    (norm_b1A2LowPhaseErrorDy_core hx hy hρ) hD
  have hlast := phaseError_mul_b1A2LocalRieszDxy_core hμ hN hD
  have hfirst : ‖b1A2LowPhaseErrorDxy x y‖ * ‖b1A2LocalRiesz μ x y‖ ≤
      4 * (2 * Real.pi) ^ 2 := by
    calc
      _ ≤ 4 * (2 * Real.pi) ^ 2 * 1 := mul_le_mul (norm_b1A2LowPhaseErrorDxy_le x y)
        (norm_b1A2LocalRiesz_le_one hμ x y) (norm_nonneg _) (by positivity)
      _ = 4 * (2 * Real.pi) ^ 2 := by ring
  change ‖partialY (partialX (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialYX_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    hAxy, hA, hAx, hAy, partialX_b1A2LocalRiesz hμ, partialY_b1A2LocalRiesz hμ,
    partialY_b1A2LocalRieszDx hμ]
  calc
    _ ≤ ‖b1A2LowPhaseErrorDxy x y‖ * ‖b1A2LocalRiesz μ x y‖ +
        ‖b1A2LowPhaseErrorDx x y‖ * ‖b1A2LocalRieszDy μ x y‖ +
        ‖b1A2LowPhaseErrorDy x y‖ * ‖b1A2LocalRieszDx μ x y‖ +
        ‖b1A2LowPhaseError x y‖ * ‖b1A2LocalRieszDxy μ x y‖ :=
      norm_phase_four_products_le
    _ ≤ 4 * (2 * Real.pi) ^ 2 + 4096 * (2 * Real.pi) ^ 2 +
        4096 * (2 * Real.pi) ^ 2 + 12 * (2 * Real.pi) ^ 4 := by
      exact add_le_add (add_le_add (add_le_add hfirst hcrossX) hcrossY) hlast
    _ ≤ b1A2LowPhaseCoreSecondBound := by
      unfold b1A2LowPhaseCoreSecondBound
      nlinarith [two_pi_sq_le_fourth]

lemma norm_phase_four_uniform_le {a b c d e f g h : ℂ} {K A B D : ℝ}
    (hK : 0 ≤ K) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ K)
    (hd : ‖d‖ ≤ B) (he : ‖e‖ ≤ K) (hf : ‖f‖ ≤ B) (hg : ‖g‖ ≤ K)
    (hh : ‖h‖ ≤ D) : ‖a * b + c * d + e * f + g * h‖ ≤
      K * A + K * B + K * B + K * D := by
  calc
    _ ≤ ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ + ‖e‖ * ‖f‖ + ‖g‖ * ‖h‖ :=
      norm_phase_four_products_le
    _ ≤ K * A + K * B + K * B + K * D := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul ha hb (norm_nonneg _) hK)
        (mul_le_mul hc hd (norm_nonneg _) hK))
        (mul_le_mul he hf (norm_nonneg _) hK))
        (mul_le_mul hg hh (norm_nonneg _) hK)

lemma norm_phase_three_uniform_le {a b c d g h : ℂ} {K A B D : ℝ}
    (hK : 0 ≤ K) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ K)
    (hd : ‖d‖ ≤ B) (hg : ‖g‖ ≤ K) (hh : ‖h‖ ≤ D) :
    ‖a * b + 2 * c * d + g * h‖ ≤ K * A + K * B + K * B + K * D := by
  calc
    _ ≤ ‖a‖ * ‖b‖ + 2 * (‖c‖ * ‖d‖) + ‖g‖ * ‖h‖ := norm_phase_three_products_le
    _ ≤ K * A + 2 * (K * B) + K * D := by
      exact add_le_add (add_le_add (mul_le_mul ha hb (norm_nonneg _) hK)
        (mul_le_mul_of_nonneg_left (mul_le_mul hc hd (norm_nonneg _) hK) (by norm_num)))
        (mul_le_mul hg hh (norm_nonneg _) hK)
    _ = K * A + K * B + K * B + K * D := by ring

lemma norm_b1A2LowPhaseRemainderDxx_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y)
    (hρhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialX (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseTransitionSecondBound := by
  have hD := b1A2LocalDenominator_middle_lower hμ hx hy hρlo hρhi
  change ‖partialX (partialX (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialXX_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    partialX_b1A2LocalRieszDx hμ, partialX_b1A2LocalRiesz hμ]
  calc
    _ ≤ b1A2LowPhaseCutoffSecondOrderBound * 1 +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (160 * (2 * Real.pi) ^ 2) :=
      norm_phase_three_uniform_le b1A2LowPhaseCutoffSecondOrderBound_nonneg
        (norm_partialXX_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRiesz_le_one hμ x y)
        (norm_partialX_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDx_middle hμ hD)
        (norm_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDxx_middle hμ hD)
    _ ≤ b1A2LowPhaseTransitionSecondBound := by
      calc
        _ = b1A2LowPhaseCutoffSecondOrderBound *
            (1 + 2 * (32 * (2 * Real.pi)) + 160 * (2 * Real.pi) ^ 2) := by ring
        _ ≤ b1A2LowPhaseTransitionSecondBound := by
          unfold b1A2LowPhaseTransitionSecondBound
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (2 * Real.pi)]) b1A2LowPhaseCutoffSecondOrderBound_nonneg

lemma norm_b1A2LowPhaseRemainderDyy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y)
    (hρhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialY (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseTransitionSecondBound := by
  have hD := b1A2LocalDenominator_middle_lower hμ hx hy hρlo hρhi
  change ‖partialY (partialY (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialYY_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    partialY_b1A2LocalRieszDy hμ, partialY_b1A2LocalRiesz hμ]
  calc
    _ ≤ b1A2LowPhaseCutoffSecondOrderBound * 1 +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (160 * (2 * Real.pi) ^ 2) :=
      norm_phase_three_uniform_le b1A2LowPhaseCutoffSecondOrderBound_nonneg
        (norm_partialYY_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRiesz_le_one hμ x y)
        (norm_partialY_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDy_middle hμ hD)
        (norm_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDyy_middle hμ hD)
    _ ≤ b1A2LowPhaseTransitionSecondBound := by
      calc
        _ = b1A2LowPhaseCutoffSecondOrderBound *
            (1 + 2 * (32 * (2 * Real.pi)) + 160 * (2 * Real.pi) ^ 2) := by ring
        _ ≤ b1A2LowPhaseTransitionSecondBound := by
          unfold b1A2LowPhaseTransitionSecondBound
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (2 * Real.pi)]) b1A2LowPhaseCutoffSecondOrderBound_nonneg

lemma norm_b1A2LowPhaseRemainderDxy_middle {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρlo : (1 / 16 : ℝ) ≤ b1A2LowCutoffRho x y)
    (hρhi : b1A2LowCutoffRho x y ≤ (3 / 16 : ℝ)) :
    ‖partialY (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseTransitionSecondBound := by
  have hD := b1A2LocalDenominator_middle_lower hμ hx hy hρlo hρhi
  change ‖partialY (partialX (fun x y => b1A2LowPhaseCutoffError x y *
    b1A2LocalRiesz μ x y)) x y‖ ≤ _
  simp only [partialYX_mul_phase contDiff_b1A2LowPhaseCutoffError (contDiff_b1A2LocalRiesz hμ),
    partialX_b1A2LocalRiesz hμ, partialY_b1A2LocalRiesz hμ, partialY_b1A2LocalRieszDx hμ]
  calc
    _ ≤ b1A2LowPhaseCutoffSecondOrderBound * 1 +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (32 * (2 * Real.pi)) +
        b1A2LowPhaseCutoffSecondOrderBound * (192 * (2 * Real.pi) ^ 2) :=
      norm_phase_four_uniform_le b1A2LowPhaseCutoffSecondOrderBound_nonneg
        (norm_partialXY_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRiesz_le_one hμ x y)
        (norm_partialX_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDy_middle hμ hD)
        (norm_partialY_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDx_middle hμ hD)
        (norm_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRieszDxy_middle hμ hD)
    _ = b1A2LowPhaseTransitionSecondBound := by
      unfold b1A2LowPhaseTransitionSecondBound
      ring

lemma b1A2LowPhaseRemainder_eventually_zero {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    Function.uncurry (b1A2LowPhaseRemainder μ) =ᶠ[𝓝 (x, y)] 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  filter_upwards [hopen.mem_nhds hρ] with p hp
  change ((b1A2LowCutoffReal p.1 p.2 : ℂ) *
    (b1A2LowPhase p.1 p.2 - b1A2LowPhaseTaylor p.1 p.2) * b1A2LocalRiesz μ p.1 p.2) = 0
  rw [b1A2LowCutoffReal_eq_zero hp.le]
  simp

lemma b1A2LowPhaseRemainderDxx_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialX (partialX (b1A2LowPhaseRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hx : Function.uncurry (partialX (b1A2LowPhaseRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_zero_congr_phase (b1A2LowPhaseRemainder_eventually_zero hp)
  exact partialX_zero_congr_phase hx

lemma b1A2LowPhaseRemainderDyy_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialY (partialY (b1A2LowPhaseRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hy : Function.uncurry (partialY (b1A2LowPhaseRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialY_zero_congr_phase (b1A2LowPhaseRemainder_eventually_zero hp)
  exact partialY_zero_congr_phase hy

lemma b1A2LowPhaseRemainderDxy_eq_zero_of_high {μ : ℝ} {x y : ℝ}
    (hρ : (3 / 16 : ℝ) < b1A2LowCutoffRho x y) :
    partialY (partialX (b1A2LowPhaseRemainder μ)) x y = 0 := by
  have hopen : IsOpen {p : ℝ × ℝ | (3 / 16 : ℝ) < b1A2LowCutoffRho p.1 p.2} :=
    isOpen_lt continuous_const contDiff_b1A2LowCutoffRho.continuous
  have hx : Function.uncurry (partialX (b1A2LowPhaseRemainder μ)) =ᶠ[𝓝 (x, y)] 0 := by
    filter_upwards [hopen.mem_nhds hρ] with p hp
    exact partialX_zero_congr_phase (b1A2LowPhaseRemainder_eventually_zero hp)
  exact partialY_zero_congr_phase hx

lemma contDiff_b1A2LowPhaseRemainder_phase {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowPhaseRemainder μ)) := by
  change ContDiff ℝ ∞ (Function.uncurry (fun x y =>
    b1A2LowPhaseCutoffError x y * b1A2LocalRiesz μ x y))
  exact contDiff_b1A2LowPhaseCutoffError.mul (contDiff_b1A2LocalRiesz hμ)

lemma periodic_x_b1A2LowPhaseRemainder_phase (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LowPhaseRemainder μ x y) 1 := by
  intro x
  exact congrArg₂ (· * ·) (periodic_x_b1A2LowPhaseCutoffError y x)
    (periodic_x_b1A2LocalRiesz μ y x)

lemma periodic_y_b1A2LowPhaseRemainder_phase (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2LowPhaseRemainder μ x) 1 := by
  intro y
  exact congrArg₂ (· * ·) (periodic_y_b1A2LowPhaseCutoffError x y)
    (periodic_y_b1A2LocalRiesz μ x y)

noncomputable def b1A2LowPhaseSecondDerivativeBound : ℝ :=
  b1A2LowPhaseCoreSecondBound + b1A2LowPhaseTransitionSecondBound

lemma b1A2LowPhaseSecondDerivativeBound_nonneg :
    0 ≤ b1A2LowPhaseSecondDerivativeBound := by
  unfold b1A2LowPhaseSecondDerivativeBound
  exact add_nonneg b1A2LowPhaseCoreSecondBound_nonneg
    b1A2LowPhaseTransitionSecondBound_nonneg

lemma norm_b1A2LowPhaseRemainderDxx_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖partialX (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  by_cases hcore : b1A2LowCutoffRho x y < (1 / 16 : ℝ)
  · exact (norm_b1A2LowPhaseRemainderDxx_core hμ hx hy hcore).trans (by
      unfold b1A2LowPhaseSecondDerivativeBound
      linarith [b1A2LowPhaseTransitionSecondBound_nonneg])
  by_cases hhigh : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowPhaseRemainderDxx_eq_zero_of_high hhigh, norm_zero]
    exact b1A2LowPhaseSecondDerivativeBound_nonneg
  · exact (norm_b1A2LowPhaseRemainderDxx_middle hμ hx hy (le_of_not_gt hcore)
      (le_of_not_gt hhigh)).trans (by
        unfold b1A2LowPhaseSecondDerivativeBound
        linarith [b1A2LowPhaseCoreSecondBound_nonneg])

lemma norm_b1A2LowPhaseRemainderDyy_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖partialY (partialY (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  by_cases hcore : b1A2LowCutoffRho x y < (1 / 16 : ℝ)
  · exact (norm_b1A2LowPhaseRemainderDyy_core hμ hx hy hcore).trans (by
      unfold b1A2LowPhaseSecondDerivativeBound
      linarith [b1A2LowPhaseTransitionSecondBound_nonneg])
  by_cases hhigh : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowPhaseRemainderDyy_eq_zero_of_high hhigh, norm_zero]
    exact b1A2LowPhaseSecondDerivativeBound_nonneg
  · exact (norm_b1A2LowPhaseRemainderDyy_middle hμ hx hy (le_of_not_gt hcore)
      (le_of_not_gt hhigh)).trans (by
        unfold b1A2LowPhaseSecondDerivativeBound
        linarith [b1A2LowPhaseCoreSecondBound_nonneg])

lemma norm_b1A2LowPhaseRemainderDxy_centered {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ)) :
    ‖partialY (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  by_cases hcore : b1A2LowCutoffRho x y < (1 / 16 : ℝ)
  · exact (norm_b1A2LowPhaseRemainderDxy_core hμ hx hy hcore).trans (by
      unfold b1A2LowPhaseSecondDerivativeBound
      linarith [b1A2LowPhaseTransitionSecondBound_nonneg])
  by_cases hhigh : (3 / 16 : ℝ) < b1A2LowCutoffRho x y
  · rw [b1A2LowPhaseRemainderDxy_eq_zero_of_high hhigh, norm_zero]
    exact b1A2LowPhaseSecondDerivativeBound_nonneg
  · exact (norm_b1A2LowPhaseRemainderDxy_middle hμ hx hy (le_of_not_gt hcore)
      (le_of_not_gt hhigh)).trans (by
        unfold b1A2LowPhaseSecondDerivativeBound
        linarith [b1A2LowPhaseCoreSecondBound_nonneg])

theorem norm_b1A2LowPhaseRemainderDxx_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialX (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  have hdata := periodicMixedSecondOrder_of_contDiff (contDiff_b1A2LowPhaseRemainder_phase hμ)
    (periodic_x_b1A2LowPhaseRemainder_phase μ) (periodic_y_b1A2LowPhaseRemainder_phase μ)
  apply norm_le_of_periodic_two_of_centered (f := partialX (partialX (b1A2LowPhaseRemainder μ)))
    hdata.periodic_x_mx2 _ (fun u v hu hv => norm_b1A2LowPhaseRemainderDxx_centered hμ hu hv)
  exact periodicY_partialX ((contDiff_partialX (contDiff_b1A2LowPhaseRemainder_phase hμ)).differentiable
    (by simp)) hdata.periodic_y_mx

theorem norm_b1A2LowPhaseRemainderDyy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialY (partialY (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  have hm := contDiff_b1A2LowPhaseRemainder_phase hμ
  have hdata := periodicMixedSecondOrder_of_contDiff hm
    (periodic_x_b1A2LowPhaseRemainder_phase μ) (periodic_y_b1A2LowPhaseRemainder_phase μ)
  apply norm_le_of_periodic_two_of_centered (f := partialY (partialY (b1A2LowPhaseRemainder μ)))
    _ _ (fun u v hu hv => norm_b1A2LowPhaseRemainderDyy_centered hμ hu hv)
  · exact periodicX_partialY ((contDiff_partialY hm).differentiable (by simp))
      (periodicX_partialY (hm.differentiable (by simp)) hdata.periodic_x_m)
  · exact periodicY_partialY ((contDiff_partialY hm).differentiable (by simp))
      hdata.periodic_y_my

theorem norm_b1A2LowPhaseRemainderDxy_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖partialY (partialX (b1A2LowPhaseRemainder μ)) x y‖ ≤
      b1A2LowPhaseSecondDerivativeBound := by
  have hm := contDiff_b1A2LowPhaseRemainder_phase hμ
  have hdata := periodicMixedSecondOrder_of_contDiff hm
    (periodic_x_b1A2LowPhaseRemainder_phase μ) (periodic_y_b1A2LowPhaseRemainder_phase μ)
  apply norm_le_of_periodic_two_of_centered (f := partialY (partialX (b1A2LowPhaseRemainder μ)))
    _ _ (fun u v hu hv => norm_b1A2LowPhaseRemainderDxy_centered hμ hu hv)
  · exact periodicX_partialY ((contDiff_partialX hm).differentiable (by simp)) hdata.periodic_x_mx
  · exact periodicY_partialY ((contDiff_partialX hm).differentiable (by simp)) hdata.periodic_y_mx

lemma norm_b1A2LowPhaseRemainder_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowPhaseRemainder μ x y‖ ≤ b1A2LowPhaseCutoffSecondOrderBound := by
  change ‖b1A2LowPhaseCutoffError x y * b1A2LocalRiesz μ x y‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ b1A2LowPhaseCutoffSecondOrderBound * 1 := mul_le_mul
      (norm_b1A2LowPhaseCutoffError_le x y) (norm_b1A2LocalRiesz_le_one hμ x y)
      (norm_nonneg _) b1A2LowPhaseCutoffSecondOrderBound_nonneg
    _ = b1A2LowPhaseCutoffSecondOrderBound := by ring

noncomputable def b1A2LowPhaseL1Bound : ℝ :=
  b1A2LowPhaseCutoffSecondOrderBound +
    (b1A2LowPhaseSecondDerivativeBound / (2 * Real.pi) ^ 2 +
      b1A2LowPhaseSecondDerivativeBound / (2 * Real.pi) ^ 2) *
        (∑' n : ℤ, quadraticWeightSecondOrder n) +
    ((∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
        quadraticWeightSecondOrder (n 1)) +
      (2 * Real.pi)⁻¹ ^ 4 * b1A2LowPhaseSecondDerivativeBound ^ 2) / 2

theorem summable_periodicKernel2_b1A2LowPhaseRemainder_and_tsum_le {μ : ℝ}
    (hμ : 0 < μ) : Summable (periodicKernel2 (b1A2LowPhaseRemainder μ)) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 (b1A2LowPhaseRemainder μ) n‖) ≤
        b1A2LowPhaseL1Bound := by
  unfold b1A2LowPhaseL1Bound
  apply summable_periodicKernel2_secondOrder_and_tsum_le
    (periodicMixedSecondOrder_of_contDiff (contDiff_b1A2LowPhaseRemainder_phase hμ)
      (periodic_x_b1A2LowPhaseRemainder_phase μ) (periodic_y_b1A2LowPhaseRemainder_phase μ))
    b1A2LowPhaseCutoffSecondOrderBound_nonneg b1A2LowPhaseSecondDerivativeBound_nonneg
    b1A2LowPhaseSecondDerivativeBound_nonneg
  · intro x _ y _
    exact norm_b1A2LowPhaseRemainder_le hμ x y
  · intro x _ y _
    exact norm_b1A2LowPhaseRemainderDxx_le hμ x y
  · intro x _ y _
    exact norm_b1A2LowPhaseRemainderDyy_le hμ x y
  · intro x _ y _
    exact norm_b1A2LowPhaseRemainderDxy_le hμ x y

/-- Absolute summability of every entry and every row of a raw convolution on
`TwoIndex`.  Reindexing uses `(k,m) ↦ (k+m,m)`. -/
lemma summable_convolution_entry_family {K f : TwoIndex → ℂ}
    (hK : Summable K) (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun p : TwoIndex × TwoIndex => ‖K (p.1 - p.2) * f p.2‖) := by
  let e : TwoIndex × TwoIndex ≃ TwoIndex × TwoIndex :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have hKnorm : Summable (fun k => ‖K k‖) := hK.norm
  have hp : Summable (fun p : TwoIndex × TwoIndex => ‖K p.1‖ * ‖f p.2‖) := by
    have hp0 : ∀ p : TwoIndex × TwoIndex, 0 ≤ ‖K p.1‖ * ‖f p.2‖ := by
      intro p; positivity
    simpa only [norm_mul, Real.norm_of_nonneg (hp0 _)] using hKnorm.mul_norm hf
  have he : Summable ((fun p : TwoIndex × TwoIndex => ‖K (p.1 - p.2) * f p.2‖) ∘ e) := by
    apply hp.congr
    intro p
    dsimp only [e, Function.comp_def]
    rw [Equiv.coe_fn_mk, add_sub_cancel_right, norm_mul]
  have hfinal := e.summable_iff.mp he
  simpa only [Function.comp_def, norm_mul] using hfinal

lemma eLpNorm_one_count_eq_ofReal_tsum_norm {v : TwoIndex → ℂ}
    (hv : Summable (fun n => ‖v n‖)) :
    eLpNorm v 1 Measure.count = ENNReal.ofReal (∑' n, ‖v n‖) := by
  rw [eLpNorm_one_eq_lintegral_enorm, MeasureTheory.lintegral_count]
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (v n)) hv]

theorem hasStrongType_one_one_phaseConvolution_of_tsum_norm_le {K : TwoIndex → ℂ}
    (hK : Summable K) {B : ℝ} (hB0 : 0 ≤ B)
    (hKB : (∑' n, ‖K n‖) ≤ B) :
    HasStrongType (kernelConvolution K) 1 1 Measure.count Measure.count
      (ENNReal.ofReal B) := by
  intro f hf
  have hfint : Integrable f Measure.count := MeasureTheory.memLp_one_iff_integrable.mp hf
  have hfnorm : Summable (fun m => ‖f m‖) := integrable_count_iff.mp hfint
  let F : TwoIndex × TwoIndex → ℝ := fun p => ‖K (p.1 - p.2)‖ * ‖f p.2‖
  have hF : Summable F := by
    have h := summable_convolution_entry_family hK hfnorm
    simpa only [F, norm_mul] using h
  have hpoint (n : TwoIndex) : ‖kernelConvolution K f n‖ ≤ ∑' m, F (n, m) := by
    have hrow : Summable (fun m => K (n - m) * f m) :=
      summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
        (by norm_num) (by norm_num) hK (Or.inl hf) n
    simpa only [F, norm_mul, kernelConvolution] using norm_tsum_le_tsum_norm hrow.norm
  have hrows : Summable (fun n => ∑' m, F (n, m)) := hF.prod
  have hout : Summable (fun n => ‖kernelConvolution K f n‖) :=
    hrows.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  have hreal : (∑' n, ‖kernelConvolution K f n‖) ≤ B * ∑' m, ‖f m‖ := by
    calc
      _ ≤ ∑' n, ∑' m, F (n, m) := Summable.tsum_le_tsum hpoint hout hrows
      _ = ∑' p : TwoIndex × TwoIndex, F p := hF.tsum_prod.symm
      _ = ∑' p : TwoIndex × TwoIndex, ‖K p.1‖ * ‖f p.2‖ := by
        let e : TwoIndex × TwoIndex ≃ TwoIndex × TwoIndex :=
          { toFun := fun p => (p.1 + p.2, p.2)
            invFun := fun p => (p.1 - p.2, p.2)
            left_inv := by intro p; simp
            right_inv := by intro p; simp }
        have he : (∑' p : TwoIndex × TwoIndex, F (e p)) =
            ∑' p : TwoIndex × TwoIndex, ‖K p.1‖ * ‖f p.2‖ := by
          apply tsum_congr
          intro p
          dsimp only [e, F]
          rw [Equiv.coe_fn_mk, add_sub_cancel_right] <;> simp
        exact (e.tsum_eq F).symm.trans he
      _ = ∑' k, ∑' m, ‖K k‖ * ‖f m‖ := by
        have hprod : Summable (fun p : TwoIndex × TwoIndex => ‖K p.1‖ * ‖f p.2‖) := by
          have hp0 : ∀ p : TwoIndex × TwoIndex, 0 ≤ ‖K p.1‖ * ‖f p.2‖ := by
            intro p; positivity
          simpa only [norm_mul, Real.norm_of_nonneg (hp0 _)] using hK.norm.mul_norm hfnorm
        exact hprod.tsum_prod
      _ = (∑' k, ‖K k‖) * ∑' m, ‖f m‖ := by
        apply (tsum_congr (fun k => tsum_mul_left)).trans
        exact tsum_mul_right
      _ ≤ B * ∑' m, ‖f m‖ :=
        mul_le_mul_of_nonneg_right hKB (tsum_nonneg (fun m => norm_nonneg _))
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_one_count_eq_ofReal_tsum_norm hout,
    eLpNorm_one_count_eq_ofReal_tsum_norm hfnorm, ← ENNReal.ofReal_mul hB0]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The requested genuine phase-error strong-`(1,1)` endpoint, with one
mass-independent constant obtained from absolute kernel summability. -/
theorem hasStrongType_one_one_b1A2LowPhaseRemainder {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicKernel2 (b1A2LowPhaseRemainder μ)))
      1 1 Measure.count Measure.count (ENNReal.ofReal b1A2LowPhaseL1Bound) := by
  have h := summable_periodicKernel2_b1A2LowPhaseRemainder_and_tsum_le hμ
  exact hasStrongType_one_one_phaseConvolution_of_tsum_norm_le h.1
    (by
      have h0 := b1A2LowPhaseCutoffSecondOrderBound_nonneg
      have h2 := b1A2LowPhaseSecondDerivativeBound_nonneg
      have hq : 0 ≤ ∑' n : ℤ, quadraticWeightSecondOrder n :=
        tsum_nonneg quadraticWeightSecondOrder_nonneg
      have hqq : 0 ≤ ∑' n : TwoIndex, quadraticWeightSecondOrder (n 0) *
          quadraticWeightSecondOrder (n 1) :=
        tsum_nonneg (fun n => mul_nonneg (quadraticWeightSecondOrder_nonneg _)
          (quadraticWeightSecondOrder_nonneg _))
      unfold b1A2LowPhaseL1Bound
      positivity)
    h.2

end
end SquareIce.MassiveMultiplier
