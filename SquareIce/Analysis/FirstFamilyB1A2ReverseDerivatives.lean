import SquareIce.Analysis.FirstFamilyB1A2

/-!
# Reverse mixed partials for the literal `b₁ A₂` symbol

The main `FirstFamilyB1A2` module computes mixed partials by differentiating
first in the second coordinate and then in the first. The exact negative
coordinate swap identifying `b₂ A₁` with `b₁ A₂` also needs the reverse order.
This file proves those identities directly by the quotient and product rules;
it does not assert or use coordinate symmetry of `b₁ A₂`.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

private lemma hasDerivAt_neg_complex_b2A1 {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (h : HasDerivAt f f' x) : HasDerivAt (fun t => -f t) (-f') x := by
  have hn := h.neg
  change HasDerivAt (-f) (-f') x at hn
  exact hn

/-- The reverse `(1,1)` quotient derivative was already present as a negative
complex derivative in `FirstFamilyB1A2`; expose its real form here. -/
lemma hasDerivAt_transverseMassQuotientX_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientX μ x t)
      (transverseMassQuotientXY μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have h := (((hasDerivAt_transverseMassNumerator_y μ y).mul_const
    (lambdaD1 x)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientX, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
      Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientXY, Pi.neg_apply, Pi.div_apply, Pi.mul_apply,
      Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

/-- Direct `y` derivative of the second pure-`x` quotient derivative. This is
the only higher reverse quotient rule not already in the accepted module. -/
lemma hasDerivAt_transverseMassQuotientX2_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => transverseMassQuotientX2 μ x t)
      (transverseMassQuotientX2Y μ x y) y := by
  have hQ := hasDerivAt_massiveDenominator_y μ x y
  have hQ0 := (massiveDenominator_pos (x := x) (y := y) hμ).ne'
  have hN := hasDerivAt_transverseMassNumerator_y μ y
  have hT1 := ((hN.mul_const (lambdaD2 x)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).neg
  have hT2 := ((hN.mul_const (lambdaD1 x ^ 2)).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℝ)
  convert hT1.add hT2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [transverseMassQuotientX2, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [transverseMassQuotientX2Y, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

/-- Reverse mixed derivative of the first trigonometric polynomial factor. -/
lemma hasDerivAt_firstFamilyB1A2PolyX_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyX x t)
      (firstFamilyB1A2PolyXY x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul
    (unitExp x * Complex.I)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyX, firstFamilyB1A2PolyXY]
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- `y` derivative of the mixed trigonometric polynomial factor. -/
lemma hasDerivAt_firstFamilyB1A2PolyXY_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyXY x t)
      (firstFamilyB1A2PolyXY2 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (-unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyXY, firstFamilyB1A2PolyXY2]
  ring

/-- Reverse mixed derivative of the second pure-`x` polynomial factor. -/
lemma hasDerivAt_firstFamilyB1A2PolyX2_y (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2PolyX2 x t)
      (firstFamilyB1A2PolyX2Y x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul (-unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstFamilyB1A2PolyX2, firstFamilyB1A2PolyX2Y]
  ring

lemma hasDerivAt_neg_transverseMassQuotientX_y_b2A1 {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientX μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientXY μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b2A1
      (hasDerivAt_transverseMassQuotientX_y hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientX2_y_b2A1 {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientX2 μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientX2Y μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b2A1
      (hasDerivAt_transverseMassQuotientX2_y hμ x y).ofReal_comp

lemma hasDerivAt_neg_transverseMassQuotientXY_y_b2A1 {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) :
    HasDerivAt (fun t => (-(transverseMassQuotientXY μ x t : ℝ) : ℂ))
      (-(transverseMassQuotientXY2 μ x y : ℝ) : ℂ) y := by
  simpa only [Pi.neg_apply, Complex.ofReal_neg] using
    hasDerivAt_neg_complex_b2A1
      (hasDerivAt_transverseMassQuotientXY_y hμ x y).ofReal_comp

/-- Reverse mixed derivative of the normalized product, computed by the
product rule from the explicit `FactorD1X` formula. -/
lemma hasDerivAt_firstFamilyB1A2FactorD1X_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD1X μ x t)
      (firstFamilyB1A2FactorXY μ x y) y := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyX_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientX_y_b2A1 hμ x y)
  convert h1.add h2 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorXY, Pi.add_apply, Pi.mul_apply]
    ring

/-- The `(1,2)` reverse product derivative, again directly from the displayed
formula rather than from a mixed-partials symmetry theorem. -/
lemma hasDerivAt_firstFamilyB1A2FactorXY_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorXY μ x t)
      (firstFamilyB1A2FactorXY2 μ x y) y := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyXY_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y)
  have h2 := (hasDerivAt_firstFamilyB1A2PolyY_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientX_y_b2A1 hμ x y)
  have h3 := (hasDerivAt_firstFamilyB1A2PolyX_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientY hμ x y)
  have h4 := (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientXY_y_b2A1 hμ x y)
  convert h1.add h2 |>.add h3 |>.add h4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstFamilyB1A2FactorXY2, Pi.add_apply, Pi.mul_apply]
    ring

/-- The `(2,1)` reverse product derivative. -/
lemma hasDerivAt_firstFamilyB1A2FactorD2X_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2FactorD2X μ x t)
      (firstFamilyB1A2FactorX2Y μ x y) y := by
  have h1 := (hasDerivAt_firstFamilyB1A2PolyX2_y x y).mul
    (hasDerivAt_one_sub_transverseMassQuotient_y hμ x y)
  have h2 := ((hasDerivAt_firstFamilyB1A2PolyX_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientX_y_b2A1 hμ x y)).const_mul (2 : ℂ)
  have h3 := (hasDerivAt_firstFamilyB1A2Poly_y x y).mul
    (hasDerivAt_neg_transverseMassQuotientX2_y_b2A1 hμ x y)
  convert h1.add h2 |>.add h3 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstFamilyB1A2FactorD2X, Pi.add_apply, Pi.mul_apply]
    ring
  case e'_9 =>
    simp only [firstFamilyB1A2FactorX2Y, Pi.add_apply, Pi.mul_apply]
    ring

/-- Literal-symbol form of the reverse `(1,1)` derivative. -/
lemma hasDerivAt_firstFamilyB1A2D1X_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D1X μ x t)
      (firstFamilyB1A2XY μ x y) y := by
  simpa only [firstFamilyB1A2D1X, firstFamilyB1A2XY] using
    hasDerivAt_firstFamilyB1A2FactorD1X_y hμ x y

/-- Literal-symbol form of the reverse `(1,2)` derivative. -/
lemma hasDerivAt_firstFamilyB1A2XY_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2XY μ x t)
      (firstFamilyB1A2XY2 μ x y) y := by
  simpa only [firstFamilyB1A2XY, firstFamilyB1A2XY2] using
    hasDerivAt_firstFamilyB1A2FactorXY_y hμ x y

/-- Literal-symbol form of the reverse `(2,1)` derivative. -/
lemma hasDerivAt_firstFamilyB1A2D2X_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstFamilyB1A2D2X μ x t)
      (firstFamilyB1A2X2Y μ x y) y := by
  simpa only [firstFamilyB1A2D2X, firstFamilyB1A2X2Y] using
    hasDerivAt_firstFamilyB1A2FactorD2X_y hμ x y

end
end MassiveMultiplier
end SquareIce
