import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import SquareIce.Analysis.Multipliers.FirstFamilyLpBridge

/-!
# A localized singular-model decomposition of the literal `b₁A₂` symbol

The low-frequency model is the periodic Riesz symbol
`sin(2πx)^2 / (μ + sin(2πx)^2 + sin(2πy)^2)`, together with its
first-order `x` and `y` multiples. The tight cutoff meets no extra mass-zero
singularities away from integer frequencies. Error terms are explicit; no
mass-uniform summability or weak-(1,1) estimate is asserted for them here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse
open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Periodic radial variable for the tight low-frequency cutoff. -/
def b1A2LowCutoffRho (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) ^ 2 + Real.sin (Real.pi * y) ^ 2

lemma contDiff_b1A2LowCutoffRho :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowCutoffRho) := by
  unfold b1A2LowCutoffRho Function.uncurry
  fun_prop

lemma periodic_x_b1A2LowCutoffRho (y : ℝ) :
    Function.Periodic (fun x => b1A2LowCutoffRho x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LowCutoffRho
  rw [show Real.pi * (x + 1) = Real.pi * x + Real.pi by ring, Real.sin_add_pi]
  ring

lemma periodic_y_b1A2LowCutoffRho (x : ℝ) :
    Function.Periodic (b1A2LowCutoffRho x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LowCutoffRho
  rw [show Real.pi * (y + 1) = Real.pi * y + Real.pi by ring, Real.sin_add_pi]
  ring

/-- High cutoff: zero for `rho ≤ 1/16`, one for `rho ≥ 3/16`. -/
def b1A2LowHighCutoffReal (x y : ℝ) : ℝ :=
  Real.smoothTransition (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))

lemma contDiff_b1A2LowHighCutoffReal :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowHighCutoffReal) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_b1A2LowCutoffRho).sub contDiff_const)

lemma b1A2LowHighCutoffReal_eq_zero {x y : ℝ}
    (h : b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ)) :
    b1A2LowHighCutoffReal x y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma b1A2LowHighCutoffReal_eq_one {x y : ℝ}
    (h : (3 / 16 : ℝ) ≤ b1A2LowCutoffRho x y) :
    b1A2LowHighCutoffReal x y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

/-- The complementary low-frequency cutoff. -/
def b1A2LowCutoffReal (x y : ℝ) : ℝ := 1 - b1A2LowHighCutoffReal x y

lemma b1A2LowCutoffReal_eq_one {x y : ℝ}
    (h : b1A2LowCutoffRho x y ≤ (1 / 16 : ℝ)) :
    b1A2LowCutoffReal x y = 1 := by
  rw [b1A2LowCutoffReal, b1A2LowHighCutoffReal_eq_zero h, sub_zero]

lemma b1A2LowCutoffReal_eq_zero {x y : ℝ}
    (h : (3 / 16 : ℝ) ≤ b1A2LowCutoffRho x y) :
    b1A2LowCutoffReal x y = 0 := by
  rw [b1A2LowCutoffReal, b1A2LowHighCutoffReal_eq_one h, sub_self]

lemma rho_lt_of_b1A2LowCutoffReal_ne_zero {x y : ℝ}
    (h : b1A2LowCutoffReal x y ≠ 0) : b1A2LowCutoffRho x y < (3 / 16 : ℝ) := by
  by_contra hn
  exact h (b1A2LowCutoffReal_eq_zero (le_of_not_gt hn))

lemma contDiff_b1A2LowCutoffReal :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowCutoffReal) :=
  contDiff_const.sub contDiff_b1A2LowHighCutoffReal

lemma periodic_x_b1A2LowHighCutoffReal (y : ℝ) :
    Function.Periodic (fun x => b1A2LowHighCutoffReal x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LowHighCutoffReal
  rw [show b1A2LowCutoffRho (x + 1) y = b1A2LowCutoffRho x y from
    periodic_x_b1A2LowCutoffRho y x]

lemma periodic_y_b1A2LowHighCutoffReal (x : ℝ) :
    Function.Periodic (b1A2LowHighCutoffReal x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LowHighCutoffReal
  rw [periodic_y_b1A2LowCutoffRho x y]

lemma periodic_x_b1A2LowCutoffReal (y : ℝ) :
    Function.Periodic (fun x => b1A2LowCutoffReal x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LowCutoffReal
  rw [show b1A2LowHighCutoffReal (x + 1) y = b1A2LowHighCutoffReal x y from
    periodic_x_b1A2LowHighCutoffReal y x]

lemma periodic_y_b1A2LowCutoffReal (x : ℝ) :
    Function.Periodic (b1A2LowCutoffReal x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LowCutoffReal
  rw [periodic_y_b1A2LowHighCutoffReal x y]

/-- Complex-valued low cutoff. -/
def b1A2LowCutoff (x y : ℝ) : ℂ := (b1A2LowCutoffReal x y : ℂ)

lemma b1A2LowCutoffReal_nonneg (x y : ℝ) : 0 ≤ b1A2LowCutoffReal x y := by
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  linarith [Real.smoothTransition.le_one (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]

lemma b1A2LowCutoffReal_le_one (x y : ℝ) : b1A2LowCutoffReal x y ≤ 1 := by
  unfold b1A2LowCutoffReal b1A2LowHighCutoffReal
  linarith [Real.smoothTransition.nonneg (8 * b1A2LowCutoffRho x y - (1 / 2 : ℝ))]

lemma norm_b1A2LowCutoff_le_one (x y : ℝ) : ‖b1A2LowCutoff x y‖ ≤ 1 := by
  rw [b1A2LowCutoff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (b1A2LowCutoffReal_nonneg x y)]
  exact b1A2LowCutoffReal_le_one x y

lemma contDiff_b1A2LowCutoff : ContDiff ℝ ∞ (Function.uncurry b1A2LowCutoff) :=
  Complex.ofRealCLM.contDiff.comp contDiff_b1A2LowCutoffReal

lemma periodic_x_b1A2LowCutoff (y : ℝ) :
    Function.Periodic (fun x => b1A2LowCutoff x y) 1 := by
  intro x
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2LowCutoffReal y x)

lemma periodic_y_b1A2LowCutoff (x : ℝ) :
    Function.Periodic (b1A2LowCutoff x) 1 := by
  intro y
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2LowCutoffReal x y)

/-- High and low parts with the tight complementary cutoff. -/
def b1A2TightHighSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  (b1A2LowHighCutoffReal x y : ℂ) * periodicB1A2 μ x y

def b1A2LowSymbol (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * periodicB1A2 μ x y

lemma b1A2TightHigh_add_low (μ : ℝ) (x y : ℝ) :
    b1A2TightHighSymbol μ x y + b1A2LowSymbol μ x y = periodicB1A2 μ x y := by
  unfold b1A2TightHighSymbol b1A2LowSymbol b1A2LowCutoff b1A2LowCutoffReal
  push_cast
  ring

lemma contDiff_b1A2TightHighSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2TightHighSymbol μ)) := by
  exact (Complex.ofRealCLM.contDiff.comp contDiff_b1A2LowHighCutoffReal).mul
    (contDiff_periodicB1A2 hμ)

lemma contDiff_b1A2LowSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LowSymbol μ)) :=
  contDiff_b1A2LowCutoff.mul (contDiff_periodicB1A2 hμ)

/-- The sine coordinate in the explicit local Riesz model. -/
def b1A2LocalSine (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

lemma norm_b1A2LocalSine_ofReal_le_one (x : ℝ) :
    ‖(b1A2LocalSine x : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, b1A2LocalSine] using
    Real.abs_sin_le_one (2 * Real.pi * x)

lemma contDiff_b1A2LocalSine : ContDiff ℝ ∞ b1A2LocalSine := by
  unfold b1A2LocalSine
  fun_prop

lemma periodic_b1A2LocalSine : Function.Periodic b1A2LocalSine 1 := by
  intro x
  try dsimp only
  unfold b1A2LocalSine
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Denominator of the periodic local Riesz model. -/
def b1A2LocalDenominator (μ x y : ℝ) : ℝ :=
  μ + b1A2LocalSine x ^ 2 + b1A2LocalSine y ^ 2

lemma b1A2LocalDenominator_pos {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    0 < b1A2LocalDenominator μ x y := by
  unfold b1A2LocalDenominator
  positivity

lemma contDiff_b1A2LocalDenominator (μ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalDenominator μ)) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => b1A2LocalSine p.1) :=
    contDiff_b1A2LocalSine.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => b1A2LocalSine p.2) :=
    contDiff_b1A2LocalSine.comp contDiff_snd
  exact (contDiff_const.add (hx.pow 2)).add (hy.pow 2)

lemma periodic_x_b1A2LocalDenominator (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalDenominator μ x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LocalDenominator
  rw [periodic_b1A2LocalSine x]

lemma periodic_y_b1A2LocalDenominator (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2LocalDenominator μ x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LocalDenominator
  rw [periodic_b1A2LocalSine y]

/-- Scalar periodic Riesz symbol `u²/(μ+u²+v²)`. -/
def b1A2LocalRieszReal (μ x y : ℝ) : ℝ :=
  b1A2LocalSine x ^ 2 / b1A2LocalDenominator μ x y

lemma contDiff_b1A2LocalRieszReal {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszReal μ)) := by
  apply ContDiff.div
  · exact (contDiff_b1A2LocalSine.comp contDiff_fst).pow 2
  · exact contDiff_b1A2LocalDenominator μ
  · intro p
    exact (b1A2LocalDenominator_pos hμ p.1 p.2).ne'

lemma periodic_x_b1A2LocalRieszReal (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRieszReal μ x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LocalRieszReal
  rw [periodic_b1A2LocalSine x,
    show b1A2LocalDenominator μ (x + 1) y = b1A2LocalDenominator μ x y from
      periodic_x_b1A2LocalDenominator μ y x]

lemma periodic_y_b1A2LocalRieszReal (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2LocalRieszReal μ x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LocalRieszReal
  rw [show b1A2LocalDenominator μ x (y + 1) = b1A2LocalDenominator μ x y from
    periodic_y_b1A2LocalDenominator μ x y]

lemma b1A2LocalRieszReal_nonneg {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    0 ≤ b1A2LocalRieszReal μ x y :=
  div_nonneg (sq_nonneg _) (b1A2LocalDenominator_pos hμ x y).le

lemma b1A2LocalRieszReal_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    b1A2LocalRieszReal μ x y ≤ 1 := by
  rw [b1A2LocalRieszReal, div_le_one (b1A2LocalDenominator_pos hμ x y)]
  unfold b1A2LocalDenominator
  nlinarith [sq_nonneg (b1A2LocalSine y), hμ.le]

lemma abs_b1A2LocalRieszReal_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |b1A2LocalRieszReal μ x y| ≤ 1 := by
  rw [abs_of_nonneg (b1A2LocalRieszReal_nonneg hμ x y)]
  exact b1A2LocalRieszReal_le_one hμ x y

/-- Complex-valued local Riesz model. -/
def b1A2LocalRiesz (μ : ℝ) (x y : ℝ) : ℂ := (b1A2LocalRieszReal μ x y : ℂ)

lemma norm_b1A2LocalRiesz_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LocalRiesz μ x y‖ ≤ 1 := by
  rw [b1A2LocalRiesz, Complex.norm_real, Real.norm_eq_abs]
  exact abs_b1A2LocalRieszReal_le_one hμ x y

lemma contDiff_b1A2LocalRiesz {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRiesz μ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LocalRieszReal hμ)

lemma periodic_x_b1A2LocalRiesz (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A2LocalRiesz μ x y) 1 := by
  intro x
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_x_b1A2LocalRieszReal μ y x)

lemma periodic_y_b1A2LocalRiesz (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A2LocalRiesz μ x) 1 := by
  intro y
  exact congrArg (fun r : ℝ => (r : ℂ)) (periodic_y_b1A2LocalRieszReal μ x y)

/-- The literal phase in period-one coordinates. -/
def b1A2LowPhase (x y : ℝ) : ℂ :=
  firstFamilyB1A2Poly (2 * Real.pi * x) (2 * Real.pi * y)

lemma contDiff_b1A2LowPhase : ContDiff ℝ ∞ (Function.uncurry b1A2LowPhase) := by
  unfold b1A2LowPhase firstFamilyB1A2Poly Function.uncurry
  exact (contDiff_unitExp.comp (by fun_prop)).mul
    ((contDiff_unitExp.comp (by fun_prop)).add contDiff_const)

lemma periodic_x_b1A2LowPhase (y : ℝ) :
    Function.Periodic (fun x => b1A2LowPhase x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LowPhase firstFamilyB1A2Poly
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    unitExp_add_two_pi]

lemma periodic_y_b1A2LowPhase (x : ℝ) :
    Function.Periodic (b1A2LowPhase x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LowPhase firstFamilyB1A2Poly
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    unitExp_add_two_pi]

/-- Constant-plus-linear Taylor model at integer frequencies. -/
def b1A2LowPhaseTaylor (x y : ℝ) : ℂ :=
  2 + 2 * Complex.I * (b1A2LocalSine x : ℂ) + Complex.I * (b1A2LocalSine y : ℂ)

lemma contDiff_b1A2LowPhaseTaylor :
    ContDiff ℝ ∞ (Function.uncurry b1A2LowPhaseTaylor) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (b1A2LocalSine p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LocalSine.comp contDiff_fst)
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (b1A2LocalSine p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_b1A2LocalSine.comp contDiff_snd)
  exact (contDiff_const.add (contDiff_const.mul hx)).add (contDiff_const.mul hy)

lemma periodic_x_b1A2LowPhaseTaylor (y : ℝ) :
    Function.Periodic (fun x => b1A2LowPhaseTaylor x y) 1 := by
  intro x
  try dsimp only
  unfold b1A2LowPhaseTaylor
  rw [periodic_b1A2LocalSine x]

lemma periodic_y_b1A2LowPhaseTaylor (x : ℝ) :
    Function.Periodic (b1A2LowPhaseTaylor x) 1 := by
  intro y
  try dsimp only
  unfold b1A2LowPhaseTaylor
  rw [periodic_b1A2LocalSine y]

/-- Literal scalar `x`-Riesz factor of the massive symbol. -/
def b1A2DiscreteRieszReal (μ x y : ℝ) : ℝ :=
  (2 - 2 * Real.cos (2 * Real.pi * x)) /
    massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)

lemma periodicB1A2_eq_phase_mul_discreteRiesz {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    periodicB1A2 μ x y =
      b1A2LowPhase x y * (b1A2DiscreteRieszReal μ x y : ℂ) := by
  rw [periodicB1A2, firstFamilyB1A2_eq_factor hμ, firstFamilyB1A2Factor,
    one_sub_transverseMassQuotient hμ]
  unfold b1A2LowPhase b1A2DiscreteRieszReal
  push_cast
  ring

lemma contDiff_b1A2DiscreteRieszReal {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A2DiscreteRieszReal μ)) := by
  apply ContDiff.div
  · exact contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2 * Real.pi * p.1))))
  · unfold massiveDenominator massiveLambda
    fun_prop
  · intro p
    exact (massiveDenominator_pos hμ).ne'

/-- Three explicit localized singular-model components. -/
def b1A2LowModelZero (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * (2 * b1A2LocalRiesz μ x y)

def b1A2LowModelX (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y *
    ((2 * Complex.I * (b1A2LocalSine x : ℂ)) * b1A2LocalRiesz μ x y)

def b1A2LowModelY (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y *
    ((Complex.I * (b1A2LocalSine y : ℂ)) * b1A2LocalRiesz μ x y)

/-- Error after subtracting the constant and linear model terms. -/
def b1A2LowPhaseRemainder (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * (b1A2LowPhase x y - b1A2LowPhaseTaylor x y) *
    b1A2LocalRiesz μ x y

/-- Error from replacing the literal Riesz factor by the local model. -/
def b1A2LowDenominatorRemainder (μ : ℝ) (x y : ℝ) : ℂ :=
  b1A2LowCutoff x y * b1A2LowPhase x y *
    ((b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y : ℝ) : ℂ)

lemma b1A2LowModel_add_expand (μ : ℝ) (x y : ℝ) :
    b1A2LowModelZero μ x y + b1A2LowModelX μ x y + b1A2LowModelY μ x y =
      b1A2LowCutoff x y * b1A2LowPhaseTaylor x y * b1A2LocalRiesz μ x y := by
  unfold b1A2LowModelZero b1A2LowModelX b1A2LowModelY b1A2LowPhaseTaylor
  ring

/-- Exact localized model/error decomposition. -/
theorem b1A2LowSymbol_eq_model_add_remainders {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    b1A2LowSymbol μ x y =
      b1A2LowModelZero μ x y + b1A2LowModelX μ x y + b1A2LowModelY μ x y +
        b1A2LowPhaseRemainder μ x y + b1A2LowDenominatorRemainder μ x y := by
  rw [b1A2LowSymbol, periodicB1A2_eq_phase_mul_discreteRiesz hμ,
    b1A2LowModel_add_expand]
  unfold b1A2LowPhaseRemainder b1A2LowDenominatorRemainder b1A2LocalRiesz
  push_cast
  ring

/-- Full six-term decomposition, including the complementary smooth high part. -/
theorem periodicB1A2_eq_tightHigh_add_low_models {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    periodicB1A2 μ x y =
      b1A2TightHighSymbol μ x y +
        (b1A2LowModelZero μ x y + b1A2LowModelX μ x y + b1A2LowModelY μ x y +
          b1A2LowPhaseRemainder μ x y + b1A2LowDenominatorRemainder μ x y) := by
  rw [← b1A2LowSymbol_eq_model_add_remainders hμ]
  exact (b1A2TightHigh_add_low μ x y).symm

/-- The quartic error in `2-2cos θ = sin²θ + (1-cos θ)²`. -/
def b1A2LocalCosError (x : ℝ) : ℝ := (1 - Real.cos (2 * Real.pi * x)) ^ 2

lemma two_sub_two_cos_eq_sin_sq_add_cosError (x : ℝ) :
    2 - 2 * Real.cos (2 * Real.pi * x) =
      b1A2LocalSine x ^ 2 + b1A2LocalCosError x := by
  unfold b1A2LocalSine b1A2LocalCosError
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

lemma massiveDenominator_eq_local_add_errors (μ x y : ℝ) :
    massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) =
      b1A2LocalDenominator μ x y + b1A2LocalCosError x + b1A2LocalCosError y := by
  unfold massiveDenominator massiveLambda b1A2LocalDenominator
  have hx := two_sub_two_cos_eq_sin_sq_add_cosError x
  have hy := two_sub_two_cos_eq_sin_sq_add_cosError y
  linarith

/-- Exact rational formula for the denominator remainder. -/
theorem b1A2DiscreteRiesz_sub_local {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    b1A2DiscreteRieszReal μ x y - b1A2LocalRieszReal μ x y =
      (b1A2LocalCosError x * b1A2LocalDenominator μ x y -
        b1A2LocalSine x ^ 2 * (b1A2LocalCosError x + b1A2LocalCosError y)) /
        (b1A2LocalDenominator μ x y *
          massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y)) := by
  have hC := (b1A2LocalDenominator_pos hμ x y).ne'
  have hQ := (massiveDenominator_pos (x := 2 * Real.pi * x)
    (y := 2 * Real.pi * y) hμ).ne'
  have hQ' : b1A2LocalDenominator μ x y + b1A2LocalCosError x +
      b1A2LocalCosError y ≠ 0 := by
    rw [← massiveDenominator_eq_local_add_errors]
    exact hQ
  rw [b1A2DiscreteRieszReal, b1A2LocalRieszReal,
    two_sub_two_cos_eq_sin_sq_add_cosError x, massiveDenominator_eq_local_add_errors]
  field_simp [hC, hQ']
  ring

end

end SquareIce.MassiveMultiplier
