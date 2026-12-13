import SquareIce.Analysis.Multipliers.Symbols.MassiveSymbolMixedBounds

/-!
# The `b₂ A₂` member of the first massive-symbol family

This file treats the literal component
`(exp (i θ₂) - 1) * A₂(θ) / (μ + Λ(θ))` from
`eq:massive.multiplier.symbols`.  It uses the exact algebraic identity
`A₂(x,y) = -A₁(y,x)`, and hence writes the new component as the negative
coordinate swap of `firstMassiveSymbol`.  No model symmetry or conjugation is
assumed.

All coordinate partials through total order three are computed.  The mixed
partials are written with the `y` derivatives first and the `x` derivatives
second, which makes the coordinate-swap proof explicit.  Uniform Mikhlin
bounds follow from the already proved bounds for the literal `b₁ A₁` member.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- The exact `b₂ A₂` first-family symbol, with `b₂ = exp(iθ₂) - 1`. -/
noncomputable def firstFamilyB2A2 (μ x y : ℝ) : ℂ :=
  (unitExp y - 1) * Transverse.A2 x y / (massiveDenominator μ x y : ℂ)

/-- Direct identification with the paper's expression in
`eq:massive.multiplier.symbols`. -/
theorem firstFamilyB2A2_eq_paper (μ x y : ℝ) :
    firstFamilyB2A2 μ x y =
      (unitExp y - 1) * Transverse.A2 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [firstFamilyB2A2, massiveDenominator, massiveLambda_eq_complexGradientSymbol]

lemma massiveDenominator_comm (μ x y : ℝ) :
    massiveDenominator μ x y = massiveDenominator μ y x := by
  unfold massiveDenominator massiveLambda
  ring

/-- The exact negative coordinate-swap identity. -/
theorem firstFamilyB2A2_eq_neg_swap (μ x y : ℝ) :
    firstFamilyB2A2 μ x y = -firstMassiveSymbol μ y x := by
  rw [firstFamilyB2A2, firstMassiveSymbol, massiveNumerator, gradientComponent,
    Transverse.A1, Transverse.A2, massiveDenominator_comm μ x y]
  ring

/-- Closed forms for the pure `x` and pure `y` derivatives. -/
noncomputable def firstFamilyB2A2D1X (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolY1 μ y x

noncomputable def firstFamilyB2A2D2X (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolY2 μ y x

noncomputable def firstFamilyB2A2D3X (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolY3 μ y x

noncomputable def firstFamilyB2A2D1Y (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolD1 μ y x

noncomputable def firstFamilyB2A2D2Y (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolD2 μ y x

noncomputable def firstFamilyB2A2D3Y (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolD3 μ y x

/-- `XY`, `X2Y`, and `XY2` denote respectively `(1,1)`, `(2,1)`, and
`(1,2)` coordinate partials. -/
noncomputable def firstFamilyB2A2XY (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolXY μ y x

noncomputable def firstFamilyB2A2X2Y (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolXY2 μ y x

noncomputable def firstFamilyB2A2XY2 (μ x y : ℝ) : ℂ :=
  -firstMassiveSymbolX2Y μ y x

private lemma hasDerivAt_neg_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => -f t) (-f') x := by
  have hn := h.neg
  change HasDerivAt (-f) (-f') x at hn
  exact hn

lemma hasDerivAt_firstFamilyB2A2_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2 μ t y)
      (firstFamilyB2A2D1X μ x y) x := by
  simpa only [firstFamilyB2A2_eq_neg_swap, firstFamilyB2A2D1X] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbol_y hμ y x)

lemma hasDerivAt_firstFamilyB2A2D1X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D1X μ t y)
      (firstFamilyB2A2D2X μ x y) x := by
  simpa only [firstFamilyB2A2D1X, firstFamilyB2A2D2X] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolY1 hμ y x)

lemma hasDerivAt_firstFamilyB2A2D2X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D2X μ t y)
      (firstFamilyB2A2D3X μ x y) x := by
  simpa only [firstFamilyB2A2D2X, firstFamilyB2A2D3X] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolY2 hμ y x)

lemma hasDerivAt_firstFamilyB2A2_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2 μ x t)
      (firstFamilyB2A2D1Y μ x y) y := by
  simpa only [firstFamilyB2A2_eq_neg_swap, firstFamilyB2A2D1Y] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbol hμ y x)

lemma hasDerivAt_firstFamilyB2A2D1Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D1Y μ x t)
      (firstFamilyB2A2D2Y μ x y) y := by
  simpa only [firstFamilyB2A2D1Y, firstFamilyB2A2D2Y] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolD1 hμ y x)

lemma hasDerivAt_firstFamilyB2A2D2Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D2Y μ x t)
      (firstFamilyB2A2D3Y μ x y) y := by
  simpa only [firstFamilyB2A2D2Y, firstFamilyB2A2D3Y] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolD2 hμ y x)

lemma hasDerivAt_firstFamilyB2A2D1Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D1Y μ t y)
      (firstFamilyB2A2XY μ x y) x := by
  simpa only [firstFamilyB2A2D1Y, firstFamilyB2A2XY] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolD1_y hμ y x)

lemma hasDerivAt_firstFamilyB2A2D2Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2D2Y μ t y)
      (firstFamilyB2A2XY2 μ x y) x := by
  simpa only [firstFamilyB2A2D2Y, firstFamilyB2A2XY2] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolD2_y hμ y x)

lemma hasDerivAt_firstFamilyB2A2XY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A2XY μ t y)
      (firstFamilyB2A2X2Y μ x y) x := by
  simpa only [firstFamilyB2A2XY, firstFamilyB2A2X2Y] using
    hasDerivAt_neg_complex (hasDerivAt_firstMassiveSymbolXY_y hμ y x)

lemma iteratedDeriv_zero_firstFamilyB2A2_x (μ y : ℝ) :
    iteratedDeriv 0 (fun x => firstFamilyB2A2 μ x y) =
      fun x => firstFamilyB2A2 μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB2A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 1 (fun x => firstFamilyB2A2 μ x y) =
      fun x => firstFamilyB2A2D1X μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_firstFamilyB2A2_x hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB2A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 2 (fun x => firstFamilyB2A2 μ x y) =
      fun x => firstFamilyB2A2D2X μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstFamilyB2A2_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB2A2D1X hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB2A2_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 3 (fun x => firstFamilyB2A2 μ x y) =
      fun x => firstFamilyB2A2D3X μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstFamilyB2A2_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB2A2D2X hμ x y).deriv

lemma iteratedDeriv_zero_firstFamilyB2A2_y (μ x : ℝ) :
    iteratedDeriv 0 (fun y => firstFamilyB2A2 μ x y) =
      fun y => firstFamilyB2A2 μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB2A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 1 (fun y => firstFamilyB2A2 μ x y) =
      fun y => firstFamilyB2A2D1Y μ x y := by
  rw [iteratedDeriv_one]
  funext y
  exact (hasDerivAt_firstFamilyB2A2_y hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB2A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (fun y => firstFamilyB2A2 μ x y) =
      fun y => firstFamilyB2A2D2Y μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstFamilyB2A2_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB2A2D1Y hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB2A2_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 3 (fun y => firstFamilyB2A2 μ x y) =
      fun y => firstFamilyB2A2D3Y μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstFamilyB2A2_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB2A2D2Y hμ x y).deriv

/-- Exact `(1,1)` partial, differentiating first in `y` and then in `x`. -/
lemma mixedDeriv_one_one_firstFamilyB2A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) x =
      firstFamilyB2A2XY μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) =
      (fun t => firstFamilyB2A2D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB2A2_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB2A2D1Y_x hμ x y).deriv

/-- Exact `(1,2)` partial, differentiating twice in `y` and then in `x`. -/
lemma mixedDeriv_one_two_firstFamilyB2A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A2 μ t s) y) x =
      firstFamilyB2A2XY2 μ x y := by
  have hy : (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A2 μ t s) y) =
      (fun t => firstFamilyB2A2D2Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_two_firstFamilyB2A2_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB2A2D2Y_x hμ x y).deriv

/-- Exact `(2,1)` partial, differentiating in `y` and then twice in `x`. -/
lemma mixedDeriv_two_one_firstFamilyB2A2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) x =
      firstFamilyB2A2X2Y μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) =
      (fun t => firstFamilyB2A2D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB2A2_y hμ t) y
  have hfirst : iteratedDeriv 1 (fun t => firstFamilyB2A2D1Y μ t y) =
      (fun t => firstFamilyB2A2XY μ t y) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_firstFamilyB2A2D1Y_x hμ t y).deriv
  rw [hy, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_firstFamilyB2A2XY_x hμ x y).deriv

lemma swap_ne_zero {x y : ℝ} (hxy : (x, y) ≠ 0) : (y, x) ≠ 0 := by
  intro h
  apply hxy
  have hy : y = 0 := by simpa using congrArg Prod.fst h
  have hx : x = 0 := by simpa using congrArg Prod.snd h
  exact Prod.ext hx hy

end
end MassiveMultiplier
end SquareIce

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- Zeroth-order bound for the exact `b₂ A₂` component. -/
theorem norm_firstFamilyB2A2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2 μ x y‖ ≤ (4 / Real.pi ^ 2)⁻¹ := by
  simpa only [firstFamilyB2A2_eq_neg_swap, norm_neg] using
    (norm_firstMassiveSymbol_le hμ hy hx (swap_ne_zero hxy))

/-- First pure `x` partial bound. -/
theorem norm_firstFamilyB2A2D1X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D1X μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y := by
  simpa only [firstFamilyB2A2D1X, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolY1_le hμ hy hx (swap_ne_zero hxy))

/-- Second pure `x` partial bound. -/
theorem norm_firstFamilyB2A2D2X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D2X μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A2D2X, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolY2_le hμ hy hx (swap_ne_zero hxy))

/-- Third pure `x` partial bound. -/
theorem norm_firstFamilyB2A2D3X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D3X μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) ^ 2 * (4 / Real.pi ^ 2)⁻¹ +
        (14 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A2D3X, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolY3_le hμ hy hx (swap_ne_zero hxy))

/-- First pure `y` partial bound. -/
theorem norm_firstFamilyB2A2D1Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D1Y μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y := by
  simpa only [firstFamilyB2A2D1Y, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolD1_le hμ hy hx (swap_ne_zero hxy))

/-- Second pure `y` partial bound. -/
theorem norm_firstFamilyB2A2D2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D2Y μ x y‖ ≤
      (4 * Real.pi * (4 / Real.pi ^ 2)⁻¹ + 10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A2D2Y, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolD2_le hμ hy hx (swap_ne_zero hxy))

/-- Third pure `y` partial bound. -/
theorem norm_firstFamilyB2A2D3Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2D3Y μ x y‖ ≤
      (8 * Real.pi * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (24 * Real.pi + 12 + 2 * (Real.sqrt 2 * Real.pi)) *
          (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A2D3Y, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolD3_le hμ hy hx (swap_ne_zero hxy))

/-- Mixed `(1,1)` partial bound. -/
theorem norm_firstFamilyB2A2XY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2XY μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A2XY, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolXY_le hμ hy hx (swap_ne_zero hxy))

/-- Mixed `(2,1)` partial bound. -/
theorem norm_firstFamilyB2A2X2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2X2Y μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (4 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A2X2Y, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolXY2_le hμ hy hx (swap_ne_zero hxy))

/-- Mixed `(1,2)` partial bound. -/
theorem norm_firstFamilyB2A2XY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A2XY2 μ x y‖ ≤
      (4 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (8 * Real.pi + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A2XY2, norm_neg, frequencyRadius_comm] using
    (norm_firstMassiveSymbolX2Y_le hμ hy hx (swap_ne_zero hxy))

end
end MassiveMultiplier
end SquareIce

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- Pure `x` estimates in `iteratedDeriv` form, orders zero through three. -/
theorem norm_iteratedDeriv_firstFamilyB2A2_x {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB2A2 μ t y) x‖ ≤
        (4 / Real.pi ^ 2)⁻¹ ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB2A2 μ t y) x‖ ≤
        (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB2A2 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
          10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
          frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB2A2 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) ^ 2 * (4 / Real.pi ^ 2)⁻¹ +
          (14 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
          frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB2A2_x,
    iteratedDeriv_one_firstFamilyB2A2_x hμ,
    iteratedDeriv_two_firstFamilyB2A2_x hμ,
    iteratedDeriv_three_firstFamilyB2A2_x hμ]
  exact ⟨norm_firstFamilyB2A2_le hμ hx hy hxy,
    norm_firstFamilyB2A2D1X_le hμ hx hy hxy,
    norm_firstFamilyB2A2D2X_le hμ hx hy hxy,
    norm_firstFamilyB2A2D3X_le hμ hx hy hxy⟩

/-- Pure `y` estimates in `iteratedDeriv` form, orders zero through three. -/
theorem norm_iteratedDeriv_firstFamilyB2A2_y {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB2A2 μ x t) y‖ ≤
        (4 / Real.pi ^ 2)⁻¹ ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB2A2 μ x t) y‖ ≤
        (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB2A2 μ x t) y‖ ≤
        (4 * Real.pi * (4 / Real.pi ^ 2)⁻¹ + 10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB2A2 μ x t) y‖ ≤
        (8 * Real.pi * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
          (24 * Real.pi + 12 + 2 * (Real.sqrt 2 * Real.pi)) *
            (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
          frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB2A2_y,
    iteratedDeriv_one_firstFamilyB2A2_y hμ,
    iteratedDeriv_two_firstFamilyB2A2_y hμ,
    iteratedDeriv_three_firstFamilyB2A2_y hμ]
  exact ⟨norm_firstFamilyB2A2_le hμ hx hy hxy,
    norm_firstFamilyB2A2D1Y_le hμ hx hy hxy,
    norm_firstFamilyB2A2D2Y_le hμ hx hy hxy,
    norm_firstFamilyB2A2D3Y_le hμ hx hy hxy⟩

/-- All mixed estimates through total order three, with `y` differentiation
first and `x` differentiation second. -/
theorem norm_mixedIteratedDeriv_firstFamilyB2A2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) x‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 2
        (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A2 μ t s) y) x‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (4 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A2 μ t s) y) x‖ ≤
      (4 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (8 * Real.pi + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_one_one_firstFamilyB2A2 hμ,
    mixedDeriv_two_one_firstFamilyB2A2 hμ,
    mixedDeriv_one_two_firstFamilyB2A2 hμ]
  exact ⟨norm_firstFamilyB2A2XY_le hμ hx hy hxy,
    norm_firstFamilyB2A2X2Y_le hμ hx hy hxy,
    norm_firstFamilyB2A2XY2_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
