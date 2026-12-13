import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SquareIce.Analysis.Multipliers.SecondOrderL1
import SquareIce.Analysis.Multipliers.Symbols.FirstFamilyB1A2ReverseDerivatives

/-!
# The regular high-frequency part of the literal `b₁A₂` symbol

We use a fixed smooth periodic cutoff vanishing near every integer frequency.
This file constructs the cutoff product and its exact second derivative tower.
The singular core is left unchanged; no dyadic or weak endpoint is claimed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- The fixed periodic frequency variable used by the central cutoff. -/
def b1A2CutoffRho (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2

lemma contDiff_b1A2CutoffRho : ContDiff ℝ ∞ (Function.uncurry b1A2CutoffRho) := by
  unfold b1A2CutoffRho Function.uncurry
  fun_prop

lemma continuous_b1A2CutoffRho : Continuous (Function.uncurry b1A2CutoffRho) :=
  contDiff_b1A2CutoffRho.continuous

lemma periodic_x_b1A2CutoffRho (y : ℝ) :
    Function.Periodic (fun x => b1A2CutoffRho x y) 1 := by
  intro x
  unfold b1A2CutoffRho
  change Real.sin (Real.pi * (x + 1)) ^ 2 + Real.sin (Real.pi * y) ^ 2 = _
  rw [show Real.pi * (x + 1) = Real.pi * x + Real.pi by ring, Real.sin_add_pi]
  ring

lemma periodic_y_b1A2CutoffRho (x : ℝ) :
    Function.Periodic (b1A2CutoffRho x) 1 := by
  intro y
  unfold b1A2CutoffRho
  rw [show Real.pi * (y + 1) = Real.pi * y + Real.pi by ring, Real.sin_add_pi]
  ring

/-- The high-frequency cutoff. It is zero whenever `rho ≤ 1/16`. -/
def b1A2HighCutoffReal (x y : ℝ) : ℝ :=
  Real.smoothTransition (b1A2CutoffRho x y - (1 / 16 : ℝ))

lemma contDiff_b1A2HighCutoffReal :
    ContDiff ℝ ∞ (Function.uncurry b1A2HighCutoffReal) := by
  exact Real.smoothTransition.contDiff.comp (contDiff_b1A2CutoffRho.sub contDiff_const)

lemma periodic_x_b1A2HighCutoffReal (y : ℝ) :
    Function.Periodic (fun x => b1A2HighCutoffReal x y) 1 := by
  intro x
  unfold b1A2HighCutoffReal
  change Real.smoothTransition (b1A2CutoffRho (x + 1) y - (1 / 16 : ℝ)) =
    Real.smoothTransition (b1A2CutoffRho x y - (1 / 16 : ℝ))
  exact congrArg (fun r : ℝ => Real.smoothTransition (r - (1 / 16 : ℝ)))
    (periodic_x_b1A2CutoffRho y x)

lemma periodic_y_b1A2HighCutoffReal (x : ℝ) :
    Function.Periodic (b1A2HighCutoffReal x) 1 := by
  intro y
  unfold b1A2HighCutoffReal
  change Real.smoothTransition (b1A2CutoffRho x (y + 1) - (1 / 16 : ℝ)) =
    Real.smoothTransition (b1A2CutoffRho x y - (1 / 16 : ℝ))
  exact congrArg (fun r : ℝ => Real.smoothTransition (r - (1 / 16 : ℝ)))
    (periodic_y_b1A2CutoffRho x y)

lemma b1A2HighCutoffReal_eq_zero {x y : ℝ}
    (h : b1A2CutoffRho x y ≤ (1 / 16 : ℝ)) : b1A2HighCutoffReal x y = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The same cutoff with complex values. -/
def b1A2HighCutoff (x y : ℝ) : ℂ := (b1A2HighCutoffReal x y : ℂ)

lemma contDiff_b1A2HighCutoff : ContDiff ℝ ∞ (Function.uncurry b1A2HighCutoff) := by
  exact Complex.ofRealCLM.contDiff.comp contDiff_b1A2HighCutoffReal

lemma periodic_x_b1A2HighCutoff (y : ℝ) :
    Function.Periodic (fun x => b1A2HighCutoff x y) 1 := by
  intro x
  unfold b1A2HighCutoff
  change (b1A2HighCutoffReal (x + 1) y : ℂ) = (b1A2HighCutoffReal x y : ℂ)
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2HighCutoffReal y x)

lemma periodic_y_b1A2HighCutoff (x : ℝ) :
    Function.Periodic (b1A2HighCutoff x) 1 := by
  intro y
  unfold b1A2HighCutoff
  change (b1A2HighCutoffReal x (y + 1) : ℂ) = (b1A2HighCutoffReal x y : ℂ)
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2HighCutoffReal x y)

/-- The regular part of the literal period-one symbol. -/
def b1A2HighSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2HighCutoff x y * periodicB1A2 μ x y

lemma contDiff_b1A2HighSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2HighSymbol μ)) :=
  contDiff_b1A2HighCutoff.mul (contDiff_periodicB1A2 hμ)

lemma periodic_x_b1A2HighSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2HighSymbol μ x y) 1 := by
  intro x
  unfold b1A2HighSymbol
  change b1A2HighCutoff (x + 1) y * periodicB1A2 μ (x + 1) y =
    b1A2HighCutoff x y * periodicB1A2 μ x y
  have hc := periodic_x_b1A2HighCutoff y x
  have hm := periodic_x_periodicB1A2 μ y x
  try dsimp only at hc hm
  rw [hc, hm]

lemma periodic_y_b1A2HighSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2HighSymbol μ x) 1 := by
  intro y
  unfold b1A2HighSymbol
  change b1A2HighCutoff x (y + 1) * periodicB1A2 μ x (y + 1) =
    b1A2HighCutoff x y * periodicB1A2 μ x y
  have hc := periodic_y_b1A2HighCutoff x y
  have hm := periodic_y_periodicB1A2 μ x y
  try dsimp only at hc hm
  rw [hc, hm]

lemma hasDerivAt_two_pi_mul_high (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 * Real.pi)

lemma ofReal_two_pi_high : (((2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by
  norm_cast

/-- Literal first `x` derivative in period-one coordinates. -/
def periodicB1A2Dx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) * firstFamilyB1A2D1X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Literal second `x` derivative in period-one coordinates. -/
def periodicB1A2Dxx (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * firstFamilyB1A2D2X μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Literal first `y` derivative in period-one coordinates. -/
def periodicB1A2Dy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) * firstFamilyB1A2D1Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Literal second `y` derivative in period-one coordinates. -/
def periodicB1A2Dyy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * firstFamilyB1A2D2Y μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Literal mixed derivative in period-one coordinates. -/
def periodicB1A2Dxy (μ : ℝ) (x y : ℝ) : ℂ :=
  (((2 * Real.pi) : ℝ) : ℂ) ^ 2 * firstFamilyB1A2XY μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma hasDerivAt_periodicB1A2Dx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2 μ t y) (periodicB1A2Dx μ x y) x := by
  have h := (hasDerivAt_firstFamilyB1A2_x hμ (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)
  simpa only [Function.comp_def, periodicB1A2, periodicB1A2Dx,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul] using h

lemma hasDerivAt_periodicB1A2Dxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dx μ t y) (periodicB1A2Dxx μ x y) x := by
  have h := ((hasDerivAt_firstFamilyB1A2D1X hμ (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_two_pi_mul_high x)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB1A2Dx, periodicB1A2Dxx,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, pow_two, mul_assoc, mul_comm,
    mul_left_comm] using h

lemma hasDerivAt_periodicB1A2Dy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2 μ x t) (periodicB1A2Dy μ x y) y := by
  have h := (hasDerivAt_firstFamilyB1A2_y hμ (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)
  simpa only [Function.comp_def, periodicB1A2, periodicB1A2Dy,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul] using h

lemma hasDerivAt_periodicB1A2Dyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dy μ x t) (periodicB1A2Dyy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB1A2D1Y hμ (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB1A2Dy, periodicB1A2Dyy,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, pow_two, mul_assoc, mul_comm,
    mul_left_comm] using h

lemma hasDerivAt_periodicB1A2Dxy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => periodicB1A2Dx μ x t) (periodicB1A2Dxy μ x y) y := by
  have h := ((hasDerivAt_firstFamilyB1A2D1X_y hμ (2 * Real.pi * x) (2 * Real.pi * y)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_two_pi_mul_high y)).mul_const (((2 * Real.pi) : ℝ) : ℂ)
  simpa only [Function.comp_def, periodicB1A2Dx, periodicB1A2Dxy,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, pow_two, mul_assoc, mul_comm,
    mul_left_comm] using h

lemma partialX_periodicB1A2 {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB1A2 μ) = periodicB1A2Dx μ := by
  funext x y
  rw [partialX_eq_deriv ((contDiff_periodicB1A2 hμ).differentiable (by simp))]
  exact (hasDerivAt_periodicB1A2Dx hμ x y).deriv

lemma partialX_periodicB1A2Dx {μ : ℝ} (hμ : 0 < μ) :
    partialX (periodicB1A2Dx μ) = periodicB1A2Dxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dx μ)) := by
    rw [← partialX_periodicB1A2 hμ]
    exact (contDiff_partialX (contDiff_periodicB1A2 hμ)).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dxx hμ x y).deriv

lemma partialY_periodicB1A2 {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB1A2 μ) = periodicB1A2Dy μ := by
  funext x y
  rw [partialY_eq_deriv ((contDiff_periodicB1A2 hμ).differentiable (by simp))]
  exact (hasDerivAt_periodicB1A2Dy hμ x y).deriv

lemma partialY_periodicB1A2Dy {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB1A2Dy μ) = periodicB1A2Dyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dy μ)) := by
    rw [← partialY_periodicB1A2 hμ]
    exact (contDiff_partialY (contDiff_periodicB1A2 hμ)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dyy hμ x y).deriv

lemma partialY_periodicB1A2Dx {μ : ℝ} (hμ : 0 < μ) :
    partialY (periodicB1A2Dx μ) = periodicB1A2Dxy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (periodicB1A2Dx μ)) := by
    rw [← partialX_periodicB1A2 hμ]
    exact (contDiff_partialX (contDiff_periodicB1A2 hμ)).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_periodicB1A2Dxy hμ x y).deriv

/-- Product rule for the coordinate towers used below. -/
lemma partialX_mul_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (fun x y => f x y * g x y) =
      fun x y => partialX f x y * g x y + f x y * partialX g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y * g x y)) :=
    (hf.mul hg).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  rw [show (fun t => f t y * g t y) = (fun t => f t y) * (fun t => g t y) by
    funext t; rfl]
  exact ((hasDerivAt_partialX (hf.differentiable (by simp)) x y).mul
    (hasDerivAt_partialX (hg.differentiable (by simp)) x y)).deriv

lemma partialY_mul_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (fun x y => f x y * g x y) =
      fun x y => partialY f x y * g x y + f x y * partialY g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y * g x y)) :=
    (hf.mul hg).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  rw [show (fun t => f x t * g x t) = f x * g x by funext t; rfl]
  exact ((hasDerivAt_partialY (hf.differentiable (by simp)) x y).mul
    (hasDerivAt_partialY (hg.differentiable (by simp)) x y)).deriv

lemma partialX_add_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialX (fun x y => f x y + g x y) = fun x y => partialX f x y + partialX g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y + g x y)) :=
    (hf.add hg).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  rw [show (fun t => f t y + g t y) = (fun t => f t y) + (fun t => g t y) by
    funext t; rfl]
  exact ((hasDerivAt_partialX (hf.differentiable (by simp)) x y).add
    (hasDerivAt_partialX (hg.differentiable (by simp)) x y)).deriv

lemma partialY_add_high {f g : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    partialY (fun x y => f x y + g x y) = fun x y => partialY f x y + partialY g x y := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (fun x y => f x y + g x y)) :=
    (hf.add hg).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  rw [show (fun t => f x t + g x t) = f x + g x by funext t; rfl]
  exact ((hasDerivAt_partialY (hf.differentiable (by simp)) x y).add
    (hasDerivAt_partialY (hg.differentiable (by simp)) x y)).deriv

/-- Explicit first derivative of the cutoff product. -/
def b1A2HighDx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX b1A2HighCutoff x y * periodicB1A2 μ x y +
    b1A2HighCutoff x y * periodicB1A2Dx μ x y

/-- Explicit pure second `x` derivative of the cutoff product. -/
def b1A2HighDxx (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialX (partialX b1A2HighCutoff) x y * periodicB1A2 μ x y +
    2 * partialX b1A2HighCutoff x y * periodicB1A2Dx μ x y +
      b1A2HighCutoff x y * periodicB1A2Dxx μ x y

/-- Explicit first `y` derivative of the cutoff product. -/
def b1A2HighDy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY b1A2HighCutoff x y * periodicB1A2 μ x y +
    b1A2HighCutoff x y * periodicB1A2Dy μ x y

/-- Explicit pure second `y` derivative of the cutoff product. -/
def b1A2HighDyy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY (partialY b1A2HighCutoff) x y * periodicB1A2 μ x y +
    2 * partialY b1A2HighCutoff x y * periodicB1A2Dy μ x y +
      b1A2HighCutoff x y * periodicB1A2Dyy μ x y

/-- Explicit mixed derivative of the cutoff product. -/
def b1A2HighDxy (μ : ℝ) : ℝ → ℝ → ℂ := fun x y =>
  partialY (partialX b1A2HighCutoff) x y * periodicB1A2 μ x y +
    partialX b1A2HighCutoff x y * periodicB1A2Dy μ x y +
      partialY b1A2HighCutoff x y * periodicB1A2Dx μ x y +
        b1A2HighCutoff x y * periodicB1A2Dxy μ x y

lemma contDiff_periodicB1A2Dx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2Dx μ)) := by
  rw [← partialX_periodicB1A2 hμ]
  exact contDiff_partialX (contDiff_periodicB1A2 hμ)

lemma contDiff_periodicB1A2Dxx {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2Dxx μ)) := by
  rw [← partialX_periodicB1A2Dx hμ]
  exact contDiff_partialX (contDiff_periodicB1A2Dx hμ)

lemma contDiff_periodicB1A2Dy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2Dy μ)) := by
  rw [← partialY_periodicB1A2 hμ]
  exact contDiff_partialY (contDiff_periodicB1A2 hμ)

lemma contDiff_periodicB1A2Dyy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2Dyy μ)) := by
  rw [← partialY_periodicB1A2Dy hμ]
  exact contDiff_partialY (contDiff_periodicB1A2Dy hμ)

lemma contDiff_periodicB1A2Dxy {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB1A2Dxy μ)) := by
  rw [← partialY_periodicB1A2Dx hμ]
  exact contDiff_partialY (contDiff_periodicB1A2Dx hμ)

lemma partialX_b1A2HighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2HighSymbol μ) = b1A2HighDx μ := by
  unfold b1A2HighSymbol b1A2HighDx
  rw [partialX_mul_high contDiff_b1A2HighCutoff (contDiff_periodicB1A2 hμ),
    partialX_periodicB1A2 hμ]

lemma partialX_b1A2HighDx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2HighDx μ) = b1A2HighDxx μ := by
  unfold b1A2HighDx b1A2HighDxx
  rw [partialX_add_high
    (f := fun x y => partialX b1A2HighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2HighCutoff x y * periodicB1A2Dx μ x y)
    ((contDiff_partialX contDiff_b1A2HighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2HighCutoff.mul (contDiff_periodicB1A2Dx hμ)),
    partialX_mul_high (f := partialX b1A2HighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialX contDiff_b1A2HighCutoff) (contDiff_periodicB1A2 hμ),
    partialX_mul_high (f := b1A2HighCutoff) (g := periodicB1A2Dx μ)
      contDiff_b1A2HighCutoff (contDiff_periodicB1A2Dx hμ),
    partialX_periodicB1A2 hμ, partialX_periodicB1A2Dx hμ]
  funext x y
  ring

lemma partialY_b1A2HighSymbol {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2HighSymbol μ) = b1A2HighDy μ := by
  unfold b1A2HighSymbol b1A2HighDy
  rw [partialY_mul_high contDiff_b1A2HighCutoff (contDiff_periodicB1A2 hμ),
    partialY_periodicB1A2 hμ]

lemma partialY_b1A2HighDy {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2HighDy μ) = b1A2HighDyy μ := by
  unfold b1A2HighDy b1A2HighDyy
  rw [partialY_add_high
    (f := fun x y => partialY b1A2HighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2HighCutoff x y * periodicB1A2Dy μ x y)
    ((contDiff_partialY contDiff_b1A2HighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2HighCutoff.mul (contDiff_periodicB1A2Dy hμ)),
    partialY_mul_high (f := partialY b1A2HighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialY contDiff_b1A2HighCutoff) (contDiff_periodicB1A2 hμ),
    partialY_mul_high (f := b1A2HighCutoff) (g := periodicB1A2Dy μ)
      contDiff_b1A2HighCutoff (contDiff_periodicB1A2Dy hμ),
    partialY_periodicB1A2 hμ, partialY_periodicB1A2Dy hμ]
  funext x y
  ring

lemma partialY_b1A2HighDx {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2HighDx μ) = b1A2HighDxy μ := by
  unfold b1A2HighDx b1A2HighDxy
  rw [partialY_add_high
    (f := fun x y => partialX b1A2HighCutoff x y * periodicB1A2 μ x y)
    (g := fun x y => b1A2HighCutoff x y * periodicB1A2Dx μ x y)
    ((contDiff_partialX contDiff_b1A2HighCutoff).mul
      (contDiff_periodicB1A2 hμ))
    (contDiff_b1A2HighCutoff.mul (contDiff_periodicB1A2Dx hμ)),
    partialY_mul_high (f := partialX b1A2HighCutoff) (g := periodicB1A2 μ)
      (contDiff_partialX contDiff_b1A2HighCutoff) (contDiff_periodicB1A2 hμ),
    partialY_mul_high (f := b1A2HighCutoff) (g := periodicB1A2Dx μ)
      contDiff_b1A2HighCutoff (contDiff_periodicB1A2Dx hμ),
    partialY_periodicB1A2 hμ, partialY_periodicB1A2Dx hμ]
  funext x y
  ring

/-- The full second-order data of the actual high symbol. -/
theorem periodicMixedSecondOrder_b1A2HighSymbol {μ : ℝ} (hμ : 0 < μ) :
    PeriodicMixedSecondOrder (b1A2HighSymbol μ) (b1A2HighDx μ) (b1A2HighDxx μ)
      (b1A2HighDy μ) (b1A2HighDyy μ) (b1A2HighDxy μ) := by
  have h := periodicMixedSecondOrder_of_contDiff (contDiff_b1A2HighSymbol hμ)
    (periodic_x_b1A2HighSymbol μ) (periodic_y_b1A2HighSymbol μ)
  rw [partialX_b1A2HighSymbol hμ, partialX_b1A2HighDx hμ,
    partialY_b1A2HighSymbol hμ, partialY_b1A2HighDy hμ,
    partialY_b1A2HighDx hμ] at h
  exact h

end
end SquareIce.MassiveMultiplier
