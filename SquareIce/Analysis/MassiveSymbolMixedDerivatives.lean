import SquareIce.Analysis.MassiveSymbolYBounds

/-!
# Mixed partials of the first massive symbol through total order three

The mixed partials are represented by ordinary one-variable `HasDerivAt` and
`iteratedDeriv` statements, with the other frequency fixed.  We differentiate
first in `x`, then in `y`; exact formulas make the commutation with the pure-`y`
formulas directly checkable.  This is not a generic multiplier theorem and does
not treat the second family.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- Numerator derivatives `N_xy`, `N_xxy`, and `N_xyy`. -/
noncomputable def numeratorXY (x y : ℝ) : ℂ :=
  -2 * unitExp x ^ 2 * unitExp y

noncomputable def numeratorX2Y (x y : ℝ) : ℂ :=
  -4 * Complex.I * unitExp x ^ 2 * unitExp y

noncomputable def numeratorXY2 (x y : ℝ) : ℂ :=
  -2 * Complex.I * unitExp x ^ 2 * unitExp y

lemma hasDerivAt_numeratorD1_y (x y : ℝ) :
    HasDerivAt (fun t => numeratorD1 x t) (numeratorXY x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).const_mul
    (2 * Complex.I * unitExp x ^ 2)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorXY]
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_numeratorD2_y (x y : ℝ) :
    HasDerivAt (fun t => numeratorD2 x t) (numeratorX2Y x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).const_mul (-4 * unitExp x ^ 2)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorX2Y]
  ring

lemma hasDerivAt_numeratorXY_y (x y : ℝ) :
    HasDerivAt (fun t => numeratorXY x t) (numeratorXY2 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (-2 * unitExp x ^ 2)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorXY2]
  ring

/-- Exact mixed derivative `∂_y ∂_x` of `N / Q`. -/
noncomputable def firstMassiveSymbolXY (μ x y : ℝ) : ℂ :=
  numeratorXY x y / (massiveDenominator μ x y : ℂ) -
    numeratorD1 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    numeratorY1 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * massiveNumerator x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3

lemma hasDerivAt_firstMassiveSymbolD1_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolD1 μ x t)
      (firstMassiveSymbolXY μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hT1 := (hasDerivAt_numeratorD1_y x y).div hQ hQ0
  have hT2 := ((hasDerivAt_massiveNumerator_y x y).mul_const
    (lambdaD1 x : ℂ)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  convert hT1.sub hT2 using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstMassiveSymbolXY, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
    Nat.cast_ofNat, pow_one]
  field_simp [hQ0] <;> ring

lemma mixedDeriv_one_one_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) y =
      firstMassiveSymbolXY μ x y := by
  have hx : (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) =
      (fun t => firstMassiveSymbolD1 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstMassiveSymbol hμ t) x
  rw [hx, iteratedDeriv_one]
  exact (hasDerivAt_firstMassiveSymbolD1_y hμ x y).deriv

@[simp] lemma norm_numeratorXY (x y : ℝ) : ‖numeratorXY x y‖ = 2 := by
  simp [numeratorXY, norm_mul, norm_pow, norm_unitExp]

@[simp] lemma norm_numeratorX2Y (x y : ℝ) : ‖numeratorX2Y x y‖ = 4 := by
  simp [numeratorX2Y, norm_mul, norm_pow, norm_unitExp]

@[simp] lemma norm_numeratorXY2 (x y : ℝ) : ‖numeratorXY2 x y‖ = 2 := by
  simp [numeratorXY2, norm_mul, norm_pow, norm_unitExp]

/-- Exact mixed derivative `∂_y ∂_x²` of `N / Q`. -/
noncomputable def firstMassiveSymbolX2Y (μ x y : ℝ) : ℂ :=
  numeratorX2Y x y / (massiveDenominator μ x y : ℂ) -
    numeratorD2 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    2 * numeratorXY x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    4 * numeratorD1 x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    numeratorY1 x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * massiveNumerator x y * (lambdaD2 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    2 * numeratorY1 x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2 * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_firstMassiveSymbolD2_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolD2 μ x t)
      (firstMassiveSymbolX2Y μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hT1 := (hasDerivAt_numeratorD2_y x y).div hQ hQ0
  have hT2 := (((hasDerivAt_numeratorD1_y x y).mul_const
    (lambdaD1 x : ℂ)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (2 : ℂ)
  have hT3 := ((hasDerivAt_massiveNumerator_y x y).mul_const
    (lambdaD2 x : ℂ)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := (((hasDerivAt_massiveNumerator_y x y).mul_const
    ((lambdaD1 x : ℂ) ^ 2)).div (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstMassiveSymbolD2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [firstMassiveSymbolX2Y, Pi.pow_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_two_one_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => firstMassiveSymbol μ s t) x) y =
      firstMassiveSymbolX2Y μ x y := by
  have hx : (fun t => iteratedDeriv 2 (fun s => firstMassiveSymbol μ s t) x) =
      (fun t => firstMassiveSymbolD2 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_two_firstMassiveSymbol hμ t) x
  rw [hx, iteratedDeriv_one]
  exact (hasDerivAt_firstMassiveSymbolD2_y hμ x y).deriv

/-- Exact mixed derivative `∂_y² ∂_x` of `N / Q`. -/
noncomputable def firstMassiveSymbolXY2 (μ x y : ℝ) : ℂ :=
  numeratorXY2 x y / (massiveDenominator μ x y : ℂ) -
    2 * numeratorXY x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    numeratorD1 x y * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    numeratorY2 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * numeratorD1 x y * (lambdaD1 y : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    4 * numeratorY1 x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    2 * massiveNumerator x y * (lambdaD1 x : ℂ) * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * massiveNumerator x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_firstMassiveSymbolXY_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolXY μ x t)
      (firstMassiveSymbolXY2 μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hL1 := (hasDerivAt_lambdaD1 y).ofReal_comp
  have hT1 := (hasDerivAt_numeratorXY_y x y).div hQ hQ0
  have hT2 := ((hasDerivAt_numeratorD1_y x y).mul hL1).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT3 := ((hasDerivAt_numeratorY1 x y).mul_const
    (lambdaD1 x : ℂ)).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := ((((hasDerivAt_massiveNumerator_y x y).mul_const
    (lambdaD1 x : ℂ)).mul hL1).div
      (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstMassiveSymbolXY, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [firstMassiveSymbolXY2, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_one_two_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) y =
      firstMassiveSymbolXY2 μ x y := by
  have hx : (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) =
      (fun t => firstMassiveSymbolD1 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_one_firstMassiveSymbol hμ t) x
  have hfirst : iteratedDeriv 1 (fun t => firstMassiveSymbolD1 μ x t) =
      (fun t => firstMassiveSymbolXY μ x t) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_firstMassiveSymbolD1_y hμ x t).deriv
  rw [hx, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_firstMassiveSymbolXY_y hμ x y).deriv

end
end MassiveMultiplier
end SquareIce
