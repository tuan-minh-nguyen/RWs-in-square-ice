import SquareIce.Analysis.FirstFamilyB1A2Bounds
import SquareIce.Analysis.FirstFamilyB1A2ReverseDerivatives

/-!
# The literal `b₂ A₁` member of the first massive-symbol family

This file treats exactly
`(exp (i θ₂) - 1) * A₁(θ) / (μ + Λ(θ))` from
`eq:massive.multiplier.symbols`.  It proves the algebraic identity
`b₂A₁(x,y) = -b₁A₂(y,x)` and transfers the accepted derivative bounds only
through that explicit negative coordinate swap.  In particular, no symmetry of
`b₁A₂(x,y)` in `x` and `y` is asserted.

The reverse mixed derivatives needed by this swap are proved directly in
`FirstFamilyB1A2ReverseDerivatives`.  Every pure and mixed coordinate partial
through total order three is identified.  Uniform Mikhlin-radius bounds on the
punctured fundamental square use the same four explicit mass-independent
constants as the accepted `b₁ A₂` module.
-/

/-
Provenance: the two `FirstFamilyB1A2{,Bounds}` dependencies are unchanged
copies of the accepted `smwq89bh2/m3` sources.  The derivative organization is
adapted from the baseline `SquareIce/Analysis/FirstFamilyB2A2.lean`; the new
literal `b₂ A₁` symbol, all `b₁ A₂` reverse-product prerequisites, sign/swap
mapping, constants, bounds, and audits were checked and rebuilt in this wave.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- The exact `b₂ A₁` first-family symbol, with `b₂ = exp(iθ₂) - 1`. -/
noncomputable def firstFamilyB2A1 (μ x y : ℝ) : ℂ :=
  (unitExp y - 1) * Transverse.A1 x y / (massiveDenominator μ x y : ℂ)

/-- Direct identification with `eq:massive.multiplier.symbols` in the paper. -/
theorem firstFamilyB2A1_eq_paper (μ x y : ℝ) :
    firstFamilyB2A1 μ x y =
      (unitExp y - 1) * Transverse.A1 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [firstFamilyB2A1, massiveDenominator, massiveLambda_eq_complexGradientSymbol]

lemma massiveDenominator_comm_b2A1 (μ x y : ℝ) :
    massiveDenominator μ x y = massiveDenominator μ y x := by
  unfold massiveDenominator massiveLambda
  ring

/-- The exact negative coordinate-swap identity. -/
theorem firstFamilyB2A1_eq_neg_swap (μ x y : ℝ) :
    firstFamilyB2A1 μ x y = -firstFamilyB1A2 μ y x := by
  rw [firstFamilyB2A1, firstFamilyB1A2,
    Transverse.A1, Transverse.A2, massiveDenominator_comm_b2A1 μ x y]
  ring

/-- Closed forms for the pure `x` and pure `y` derivatives. -/
noncomputable def firstFamilyB2A1D1X (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D1Y μ y x

noncomputable def firstFamilyB2A1D2X (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D2Y μ y x

noncomputable def firstFamilyB2A1D3X (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D3Y μ y x

noncomputable def firstFamilyB2A1D1Y (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D1X μ y x

noncomputable def firstFamilyB2A1D2Y (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D2X μ y x

noncomputable def firstFamilyB2A1D3Y (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2D3X μ y x

/-- `XY`, `X2Y`, and `XY2` denote respectively `(1,1)`, `(2,1)`, and
`(1,2)` coordinate partials. -/
noncomputable def firstFamilyB2A1XY (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2XY μ y x

noncomputable def firstFamilyB2A1X2Y (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2XY2 μ y x

noncomputable def firstFamilyB2A1XY2 (μ x y : ℝ) : ℂ :=
  -firstFamilyB1A2X2Y μ y x

private lemma hasDerivAt_neg_complex_b2A1 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => -f t) (-f') x := by
  have hn := h.neg
  change HasDerivAt (-f) (-f') x at hn
  exact hn

lemma hasDerivAt_firstFamilyB2A1_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1 μ t y)
      (firstFamilyB2A1D1X μ x y) x := by
  simpa only [firstFamilyB2A1_eq_neg_swap, firstFamilyB2A1D1X] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2_y hμ y x)

lemma hasDerivAt_firstFamilyB2A1D1X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D1X μ t y)
      (firstFamilyB2A1D2X μ x y) x := by
  simpa only [firstFamilyB2A1D1X, firstFamilyB2A1D2X] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D1Y hμ y x)

lemma hasDerivAt_firstFamilyB2A1D2X {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D2X μ t y)
      (firstFamilyB2A1D3X μ x y) x := by
  simpa only [firstFamilyB2A1D2X, firstFamilyB2A1D3X] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D2Y hμ y x)

lemma hasDerivAt_firstFamilyB2A1_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1 μ x t)
      (firstFamilyB2A1D1Y μ x y) y := by
  simpa only [firstFamilyB2A1_eq_neg_swap, firstFamilyB2A1D1Y] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2_x hμ y x)

lemma hasDerivAt_firstFamilyB2A1D1Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D1Y μ x t)
      (firstFamilyB2A1D2Y μ x y) y := by
  simpa only [firstFamilyB2A1D1Y, firstFamilyB2A1D2Y] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D1X hμ y x)

lemma hasDerivAt_firstFamilyB2A1D2Y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D2Y μ x t)
      (firstFamilyB2A1D3Y μ x y) y := by
  simpa only [firstFamilyB2A1D2Y, firstFamilyB2A1D3Y] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D2X hμ y x)

lemma hasDerivAt_firstFamilyB2A1D1Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D1Y μ t y)
      (firstFamilyB2A1XY μ x y) x := by
  simpa only [firstFamilyB2A1D1Y, firstFamilyB2A1XY] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D1X_y hμ y x)

lemma hasDerivAt_firstFamilyB2A1D2Y_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1D2Y μ t y)
      (firstFamilyB2A1XY2 μ x y) x := by
  simpa only [firstFamilyB2A1D2Y, firstFamilyB2A1XY2] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2D2X_y hμ y x)

lemma hasDerivAt_firstFamilyB2A1XY_x {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB2A1XY μ t y)
      (firstFamilyB2A1X2Y μ x y) x := by
  simpa only [firstFamilyB2A1XY, firstFamilyB2A1X2Y] using
    hasDerivAt_neg_complex_b2A1 (hasDerivAt_firstFamilyB1A2XY_y hμ y x)

lemma iteratedDeriv_zero_firstFamilyB2A1_x (μ y : ℝ) :
    iteratedDeriv 0 (fun x => firstFamilyB2A1 μ x y) =
      fun x => firstFamilyB2A1 μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB2A1_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 1 (fun x => firstFamilyB2A1 μ x y) =
      fun x => firstFamilyB2A1D1X μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_firstFamilyB2A1_x hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB2A1_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 2 (fun x => firstFamilyB2A1 μ x y) =
      fun x => firstFamilyB2A1D2X μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstFamilyB2A1_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB2A1D1X hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB2A1_x {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 3 (fun x => firstFamilyB2A1 μ x y) =
      fun x => firstFamilyB2A1D3X μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstFamilyB2A1_x hμ]
  funext x
  exact (hasDerivAt_firstFamilyB2A1D2X hμ x y).deriv

lemma iteratedDeriv_zero_firstFamilyB2A1_y (μ x : ℝ) :
    iteratedDeriv 0 (fun y => firstFamilyB2A1 μ x y) =
      fun y => firstFamilyB2A1 μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstFamilyB2A1_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 1 (fun y => firstFamilyB2A1 μ x y) =
      fun y => firstFamilyB2A1D1Y μ x y := by
  rw [iteratedDeriv_one]
  funext y
  exact (hasDerivAt_firstFamilyB2A1_y hμ x y).deriv

lemma iteratedDeriv_two_firstFamilyB2A1_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (fun y => firstFamilyB2A1 μ x y) =
      fun y => firstFamilyB2A1D2Y μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstFamilyB2A1_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB2A1D1Y hμ x y).deriv

lemma iteratedDeriv_three_firstFamilyB2A1_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 3 (fun y => firstFamilyB2A1 μ x y) =
      fun y => firstFamilyB2A1D3Y μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstFamilyB2A1_y hμ]
  funext y
  exact (hasDerivAt_firstFamilyB2A1D2Y hμ x y).deriv

/-- Exact `(1,1)` partial, differentiating first in `y` and then in `x`. -/
lemma mixedDeriv_one_one_firstFamilyB2A1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) x =
      firstFamilyB2A1XY μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) =
      (fun t => firstFamilyB2A1D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB2A1_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB2A1D1Y_x hμ x y).deriv

/-- Exact `(1,2)` partial, differentiating twice in `y` and then in `x`. -/
lemma mixedDeriv_one_two_firstFamilyB2A1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A1 μ t s) y) x =
      firstFamilyB2A1XY2 μ x y := by
  have hy : (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A1 μ t s) y) =
      (fun t => firstFamilyB2A1D2Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_two_firstFamilyB2A1_y hμ t) y
  rw [hy, iteratedDeriv_one]
  exact (hasDerivAt_firstFamilyB2A1D2Y_x hμ x y).deriv

/-- Exact `(2,1)` partial, differentiating in `y` and then twice in `x`. -/
lemma mixedDeriv_two_one_firstFamilyB2A1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) x =
      firstFamilyB2A1X2Y μ x y := by
  have hy : (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) =
      (fun t => firstFamilyB2A1D1Y μ t y) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstFamilyB2A1_y hμ t) y
  have hfirst : iteratedDeriv 1 (fun t => firstFamilyB2A1D1Y μ t y) =
      (fun t => firstFamilyB2A1XY μ t y) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_firstFamilyB2A1D1Y_x hμ t y).deriv
  rw [hy, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_firstFamilyB2A1XY_x hμ x y).deriv

lemma swap_ne_zero_b2A1 {x y : ℝ} (hxy : (x, y) ≠ 0) : (y, x) ≠ 0 := by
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

/-- The four constants are independent of the mass `μ`. -/
def firstFamilyB2A1C0 : ℝ := firstFamilyB1A2C0

def firstFamilyB2A1C1 : ℝ := firstFamilyB1A2C1

def firstFamilyB2A1C2 : ℝ := firstFamilyB1A2C2

def firstFamilyB2A1C3 : ℝ := firstFamilyB1A2C3

/-- Zeroth-order mass-independent bound for the literal symbol. -/
theorem norm_firstFamilyB2A1_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖firstFamilyB2A1 μ x y‖ ≤ firstFamilyB2A1C0 := by
  simpa only [firstFamilyB2A1C0, firstFamilyB1A2C0,
    firstFamilyB2A1_eq_neg_swap, norm_neg] using
    norm_firstFamilyB1A2_le_two hμ y x

/-- First pure `x` partial bound. -/
theorem norm_firstFamilyB2A1D1X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D1X μ x y‖ ≤
      firstFamilyB2A1C1 / frequencyRadius x y := by
  simpa only [firstFamilyB2A1C1, firstFamilyB2A1D1X, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D1Y_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Second pure `x` partial bound. -/
theorem norm_firstFamilyB2A1D2X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D2X μ x y‖ ≤
      firstFamilyB2A1C2 / frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A1C2, firstFamilyB2A1D2X, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D2Y_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Third pure `x` partial bound. -/
theorem norm_firstFamilyB2A1D3X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D3X μ x y‖ ≤
      firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A1C3, firstFamilyB2A1D3X, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D3Y_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- First pure `y` partial bound. -/
theorem norm_firstFamilyB2A1D1Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D1Y μ x y‖ ≤
      firstFamilyB2A1C1 / frequencyRadius x y := by
  simpa only [firstFamilyB2A1C1, firstFamilyB2A1D1Y, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D1X_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Second pure `y` partial bound. -/
theorem norm_firstFamilyB2A1D2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D2Y μ x y‖ ≤
      firstFamilyB2A1C2 / frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A1C2, firstFamilyB2A1D2Y, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D2X_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Third pure `y` partial bound. -/
theorem norm_firstFamilyB2A1D3Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1D3Y μ x y‖ ≤
      firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A1C3, firstFamilyB2A1D3Y, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2D3X_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Mixed `(1,1)` partial bound. -/
theorem norm_firstFamilyB2A1XY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1XY μ x y‖ ≤
      firstFamilyB2A1C2 / frequencyRadius x y ^ 2 := by
  simpa only [firstFamilyB2A1C2, firstFamilyB2A1XY, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2XY_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Mixed `(2,1)` partial bound.  Note the exact swap sends this to `(1,2)`
of `b₁ A₂`; no unsubstantiated coordinate symmetry is involved. -/
theorem norm_firstFamilyB2A1X2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1X2Y μ x y‖ ≤
      firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A1C3, firstFamilyB2A1X2Y, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2XY2_le hμ hy hx (swap_ne_zero_b2A1 hxy)

/-- Mixed `(1,2)` partial bound, sent by the exact swap to `(2,1)` of
`b₁ A₂`. -/
theorem norm_firstFamilyB2A1XY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB2A1XY2 μ x y‖ ≤
      firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  simpa only [firstFamilyB2A1C3, firstFamilyB2A1XY2, norm_neg,
    frequencyRadius_comm] using
    norm_firstFamilyB1A2X2Y_le hμ hy hx (swap_ne_zero_b2A1 hxy)

end
end MassiveMultiplier
end SquareIce

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

/-- Pure `x` estimates in `iteratedDeriv` form, orders zero through three. -/
theorem norm_iteratedDeriv_firstFamilyB2A1_x {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB2A1 μ t y) x‖ ≤
        firstFamilyB2A1C0 ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB2A1 μ t y) x‖ ≤
        firstFamilyB2A1C1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB2A1 μ t y) x‖ ≤
        firstFamilyB2A1C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB2A1 μ t y) x‖ ≤
        firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB2A1_x,
    iteratedDeriv_one_firstFamilyB2A1_x hμ,
    iteratedDeriv_two_firstFamilyB2A1_x hμ,
    iteratedDeriv_three_firstFamilyB2A1_x hμ]
  exact ⟨norm_firstFamilyB2A1_le_two hμ x y,
    norm_firstFamilyB2A1D1X_le hμ hx hy hxy,
    norm_firstFamilyB2A1D2X_le hμ hx hy hxy,
    norm_firstFamilyB2A1D3X_le hμ hx hy hxy⟩

/-- Pure `y` estimates in `iteratedDeriv` form, orders zero through three. -/
theorem norm_iteratedDeriv_firstFamilyB2A1_y {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB2A1 μ x t) y‖ ≤
        firstFamilyB2A1C0 ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB2A1 μ x t) y‖ ≤
        firstFamilyB2A1C1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB2A1 μ x t) y‖ ≤
        firstFamilyB2A1C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB2A1 μ x t) y‖ ≤
        firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB2A1_y,
    iteratedDeriv_one_firstFamilyB2A1_y hμ,
    iteratedDeriv_two_firstFamilyB2A1_y hμ,
    iteratedDeriv_three_firstFamilyB2A1_y hμ]
  exact ⟨norm_firstFamilyB2A1_le_two hμ x y,
    norm_firstFamilyB2A1D1Y_le hμ hx hy hxy,
    norm_firstFamilyB2A1D2Y_le hμ hx hy hxy,
    norm_firstFamilyB2A1D3Y_le hμ hx hy hxy⟩

/-- All mixed estimates through total order three, with `y` differentiation
first and `x` differentiation second. -/
theorem norm_mixedIteratedDeriv_firstFamilyB2A1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) x‖ ≤
        firstFamilyB2A1C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 2
        (fun t => iteratedDeriv 1 (fun s => firstFamilyB2A1 μ t s) y) x‖ ≤
        firstFamilyB2A1C3 / frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 2 (fun s => firstFamilyB2A1 μ t s) y) x‖ ≤
        firstFamilyB2A1C3 / frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_one_one_firstFamilyB2A1 hμ,
    mixedDeriv_two_one_firstFamilyB2A1 hμ,
    mixedDeriv_one_two_firstFamilyB2A1 hμ]
  exact ⟨norm_firstFamilyB2A1XY_le hμ hx hy hxy,
    norm_firstFamilyB2A1X2Y_le hμ hx hy hxy,
    norm_firstFamilyB2A1XY2_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
