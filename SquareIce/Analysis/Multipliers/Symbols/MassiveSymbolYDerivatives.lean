import SquareIce.Analysis.Multipliers.Symbols.MassiveSymbolDerivatives

/-!
# Pure `θ₂` derivatives of the first massive symbol

For the actual nonsymmetric numerator `b A₁`, we use the exact factorization
`massiveNumerator x y = (unitExp x ^ 2 - 1) * (unitExp y - 1)`.
Thus no coordinate-swapped symbol is silently substituted.  This file computes
three exact derivatives in `y` of `firstMassiveSymbol μ x y`.

The constants in the norm estimates are proved consequences, not assumptions.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- The factor of the first-family numerator depending only on `x`. -/
noncomputable def numeratorXFactor (x : ℝ) : ℂ := unitExp x ^ 2 - 1

lemma unitExp_sq (x : ℝ) : unitExp x ^ 2 = unitExp (2 * x) := by
  unfold unitExp
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma massiveNumerator_eq_factor (x y : ℝ) :
    massiveNumerator x y = numeratorXFactor x * (unitExp y - 1) := by
  simp only [massiveNumerator, gradientComponent, Transverse.A1, numeratorXFactor]
  ring

lemma norm_numeratorXFactor_le (x y : ℝ) :
    ‖numeratorXFactor x‖ ≤ 2 * frequencyRadius x y := by
  calc
    ‖numeratorXFactor x‖ = ‖unitExp (2 * x) - 1‖ := by
      rw [numeratorXFactor, unitExp_sq]
    _ ≤ |2 * x| := norm_unitExp_sub_one_le _
    _ = 2 * |x| := by rw [abs_mul]; norm_num
    _ ≤ 2 * frequencyRadius x y := by
      gcongr
      exact abs_le_frequencyRadius_left x y

/-- Closed forms for the first three `y`-derivatives of the numerator. -/
noncomputable def numeratorY1 (x y : ℝ) : ℂ :=
  Complex.I * numeratorXFactor x * unitExp y

noncomputable def numeratorY2 (x y : ℝ) : ℂ :=
  -numeratorXFactor x * unitExp y

noncomputable def numeratorY3 (x y : ℝ) : ℂ :=
  -Complex.I * numeratorXFactor x * unitExp y

lemma hasDerivAt_massiveNumerator_y (x y : ℝ) :
    HasDerivAt (fun t => massiveNumerator x t) (numeratorY1 x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).const_mul (numeratorXFactor x)
  rw [show (fun t => massiveNumerator x t) =
      fun t => numeratorXFactor x * (unitExp t - 1) by
    funext t
    exact massiveNumerator_eq_factor x t]
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorY1]
  ring

lemma hasDerivAt_numeratorY1 (x y : ℝ) :
    HasDerivAt (fun t => numeratorY1 x t) (numeratorY2 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (Complex.I * numeratorXFactor x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorY2]
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_numeratorY2 (x y : ℝ) :
    HasDerivAt (fun t => numeratorY2 x t) (numeratorY3 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (-numeratorXFactor x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [numeratorY3]
  ring

lemma hasDerivAt_massiveDenominator_y (μ x y : ℝ) :
    HasDerivAt (fun t => massiveDenominator μ x t) (lambdaD1 y) y := by
  have h := (hasDerivAt_const y (μ + 4 - 2 * Real.cos x)).sub
    ((Real.hasDerivAt_cos y).const_mul (2 : ℝ))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [massiveDenominator, massiveLambda, Pi.sub_apply]
    ring
  · simp only [lambdaD1]
    ring

/-- First three exact `y`-derivatives of the resolvent quotient. -/
noncomputable def firstMassiveSymbolY1 (μ x y : ℝ) : ℂ :=
  numeratorY1 x y / (massiveDenominator μ x y : ℂ) -
    massiveNumerator x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2

noncomputable def firstMassiveSymbolY2 (μ x y : ℝ) : ℂ :=
  numeratorY2 x y / (massiveDenominator μ x y : ℂ) -
    2 * numeratorY1 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    massiveNumerator x y * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3

noncomputable def firstMassiveSymbolY3 (μ x y : ℝ) : ℂ :=
  numeratorY3 x y / (massiveDenominator μ x y : ℂ) -
    3 * numeratorY2 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    3 * numeratorY1 x y * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * numeratorY1 x y * (lambdaD1 y : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    massiveNumerator x y * (lambdaD3 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * massiveNumerator x y * (lambdaD1 y : ℂ) * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 3 /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma complex_massiveDenominator_ne_zero {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    (massiveDenominator μ x y : ℂ) ≠ 0 := by
  exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'

lemma hasDerivAt_firstMassiveSymbol_y {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbol μ x t)
      (firstMassiveSymbolY1 μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  convert (hasDerivAt_massiveNumerator_y x y).div hQ hQ0 using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstMassiveSymbolY1]
  field_simp [hQ0] <;> ring

lemma hasDerivAt_firstMassiveSymbolY1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolY1 μ x t)
      (firstMassiveSymbolY2 μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hN1 := (hasDerivAt_numeratorY1 x y).div hQ hQ0
  have hNL := ((hasDerivAt_massiveNumerator_y x y).mul
    (hasDerivAt_lambdaD1 y).ofReal_comp).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  convert hN1.sub hNL using 1
  all_goals try { with_unfolding_all rfl }
  simp only [firstMassiveSymbolY2, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
    Nat.cast_ofNat, pow_one]
  field_simp [hQ0] <;> ring

lemma hasDerivAt_firstMassiveSymbolY2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolY2 μ x t)
      (firstMassiveSymbolY3 μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hL1 := (hasDerivAt_lambdaD1 y).ofReal_comp
  have hL2 := (hasDerivAt_lambdaD2 y).ofReal_comp
  have hT1 := (hasDerivAt_numeratorY2 x y).div hQ hQ0
  have hT2 := (((hasDerivAt_numeratorY1 x y).mul hL1).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (2 : ℂ)
  have hT3 := ((hasDerivAt_massiveNumerator_y x y).mul hL2).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := (((hasDerivAt_massiveNumerator_y x y).mul (hL1.pow 2)).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [firstMassiveSymbolY2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
    ring
  · simp only [firstMassiveSymbolY3, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma iteratedDeriv_zero_firstMassiveSymbol_y (μ x : ℝ) :
    iteratedDeriv 0 (fun y => firstMassiveSymbol μ x y) =
      fun y => firstMassiveSymbol μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstMassiveSymbol_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 1 (fun y => firstMassiveSymbol μ x y) =
      fun y => firstMassiveSymbolY1 μ x y := by
  rw [iteratedDeriv_one]
  funext y
  exact (hasDerivAt_firstMassiveSymbol_y hμ x y).deriv

lemma iteratedDeriv_two_firstMassiveSymbol_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (fun y => firstMassiveSymbol μ x y) =
      fun y => firstMassiveSymbolY2 μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstMassiveSymbol_y hμ]
  funext y
  exact (hasDerivAt_firstMassiveSymbolY1 hμ x y).deriv

lemma iteratedDeriv_three_firstMassiveSymbol_y {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 3 (fun y => firstMassiveSymbol μ x y) =
      fun y => firstMassiveSymbolY3 μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstMassiveSymbol_y hμ]
  funext y
  exact (hasDerivAt_firstMassiveSymbolY2 hμ x y).deriv

end
end MassiveMultiplier
end SquareIce
