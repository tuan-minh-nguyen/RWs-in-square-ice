import SquareIce.Analysis.SecondMassiveSymbolDerivatives
import SquareIce.Analysis.MassiveSymbolYDerivatives

/-!
# Mixed partials of the second massive symbol family

We differentiate the explicit first-coordinate quotient formulas from
`SecondMassiveSymbolDerivatives` in the second coordinate. The mixed formulas
are generic in the numerator and are then instantiated to the literal complex
`Transverse.A1` and `Transverse.A2`. Derivatives are taken first in `x`, then
in `y`, exactly as for the first family.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- Exact `∂_y ∂_x` of a second-family quotient. -/
noncomputable def secondSymbolOfXY
    (N N1 Ny Nxy : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * Nxy x y / (massiveDenominator μ x y : ℂ) -
    (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    (Real.sqrt μ : ℂ) * Ny x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3

lemma hasDerivAt_secondSymbolOfD1_y {N N1 Ny Nxy : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (x y : ℝ)
    (hNy : HasDerivAt (fun t => N x t) (Ny x y) y)
    (hN1y : HasDerivAt (fun t => N1 x t) (Nxy x y) y) :
    HasDerivAt (fun t => secondSymbolOfD1 N N1 μ x t)
      (secondSymbolOfXY N N1 Ny Nxy μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hT1 := (hN1y.div hQ hQ0).const_mul (Real.sqrt μ : ℂ)
  have hT2 := ((hNy.mul_const (lambdaD1 x : ℂ)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ)
  convert hT1.sub hT2 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOfD1, Pi.sub_apply, Pi.div_apply, Pi.mul_apply,
      Pi.pow_apply]
    ring
  · simp only [secondSymbolOfXY, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_one_one_secondSymbolOf {N N1 Ny Nxy : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ)
    (hNx : ∀ u v, HasDerivAt (fun t => N t v) (N1 u v) u)
    (hNy : ∀ u v, HasDerivAt (fun t => N u t) (Ny u v) v)
    (hN1y : ∀ u v, HasDerivAt (fun t => N1 u t) (Nxy u v) v) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => secondSymbolOf N μ s t) x) y =
      secondSymbolOfXY N N1 Ny Nxy μ x y := by
  have hx : (fun t => iteratedDeriv 1 (fun s => secondSymbolOf N μ s t) x) =
      (fun t => secondSymbolOfD1 N N1 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_one_secondSymbolOf hμ hNx t) x
  rw [hx, iteratedDeriv_one]
  exact (hasDerivAt_secondSymbolOfD1_y hμ x y (hNy x y) (hN1y x y)).deriv

/-- Exact `∂_y ∂_x²` of a second-family quotient. -/
noncomputable def secondSymbolOfX2Y
    (N N1 N2 Ny Nxy Nx2y : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * Nx2y x y / (massiveDenominator μ x y : ℂ) -
    (Real.sqrt μ : ℂ) * N2 x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    2 * (Real.sqrt μ : ℂ) * Nxy x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    4 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    (Real.sqrt μ : ℂ) * Ny x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD2 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    2 * (Real.sqrt μ : ℂ) * Ny x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_secondSymbolOfD2_y {N N1 N2 Ny Nxy Nx2y : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (x y : ℝ)
    (hNy : HasDerivAt (fun t => N x t) (Ny x y) y)
    (hN1y : HasDerivAt (fun t => N1 x t) (Nxy x y) y)
    (hN2y : HasDerivAt (fun t => N2 x t) (Nx2y x y) y) :
    HasDerivAt (fun t => secondSymbolOfD2 N N1 N2 μ x t)
      (secondSymbolOfX2Y N N1 N2 Ny Nxy Nx2y μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hT1 := (hN2y.div hQ hQ0).const_mul (Real.sqrt μ : ℂ)
  have hT2 := (((hN1y.mul_const (lambdaD1 x : ℂ)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ)).const_mul (2 : ℂ)
  have hT3 := ((hNy.mul_const (lambdaD2 x : ℂ)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ)
  have hT4 := (((hNy.mul_const ((lambdaD1 x : ℂ) ^ 2)).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (Real.sqrt μ : ℂ)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOfD2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
    ring
  · simp only [secondSymbolOfX2Y, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_two_one_secondSymbolOf
    {N N1 N2 Ny Nxy Nx2y : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hNx : ∀ u v, HasDerivAt (fun t => N t v) (N1 u v) u)
    (hN1x : ∀ u v, HasDerivAt (fun t => N1 t v) (N2 u v) u)
    (hNy : ∀ u v, HasDerivAt (fun t => N u t) (Ny u v) v)
    (hN1y : ∀ u v, HasDerivAt (fun t => N1 u t) (Nxy u v) v)
    (hN2y : ∀ u v, HasDerivAt (fun t => N2 u t) (Nx2y u v) v) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => secondSymbolOf N μ s t) x) y =
      secondSymbolOfX2Y N N1 N2 Ny Nxy Nx2y μ x y := by
  have hx : (fun t => iteratedDeriv 2 (fun s => secondSymbolOf N μ s t) x) =
      (fun t => secondSymbolOfD2 N N1 N2 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_two_secondSymbolOf hμ hNx hN1x t) x
  rw [hx, iteratedDeriv_one]
  exact (hasDerivAt_secondSymbolOfD2_y hμ x y (hNy x y) (hN1y x y)
    (hN2y x y)).deriv

/-- Exact `∂_y² ∂_x` of a second-family quotient. -/
noncomputable def secondSymbolOfXY2
    (N N1 Ny Nxy Ny2 Nxy2 : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * Nxy2 x y / (massiveDenominator μ x y : ℂ) -
    2 * (Real.sqrt μ : ℂ) * Nxy x y * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    (Real.sqrt μ : ℂ) * N1 x y * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    (Real.sqrt μ : ℂ) * Ny2 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 y : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    4 * (Real.sqrt μ : ℂ) * Ny x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 +
    2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD2 y : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) *
      (lambdaD1 y : ℂ) ^ 2 / (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_secondSymbolOfXY_y {N N1 Ny Nxy Ny2 Nxy2 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (x y : ℝ)
    (hNy : HasDerivAt (fun t => N x t) (Ny x y) y)
    (hN1y : HasDerivAt (fun t => N1 x t) (Nxy x y) y)
    (hNyy : HasDerivAt (fun t => Ny x t) (Ny2 x y) y)
    (hNxyy : HasDerivAt (fun t => Nxy x t) (Nxy2 x y) y) :
    HasDerivAt (fun t => secondSymbolOfXY N N1 Ny Nxy μ x t)
      (secondSymbolOfXY2 N N1 Ny Nxy Ny2 Nxy2 μ x y) y := by
  have hQ := (hasDerivAt_massiveDenominator_y μ x y).ofReal_comp
  have hQ0 := complex_massiveDenominator_ne_zero hμ x y
  have hL1 := (hasDerivAt_lambdaD1 y).ofReal_comp
  have hT1 := (hNxyy.div hQ hQ0).const_mul (Real.sqrt μ : ℂ)
  have hT2 := ((hN1y.mul hL1).div (hQ.pow 2)
    (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ)
  have hT3 := ((hNyy.mul_const (lambdaD1 x : ℂ)).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ)
  have hT4 := ((((hNy.mul_const (lambdaD1 x : ℂ)).mul hL1).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (Real.sqrt μ : ℂ)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOfXY, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
    ring
  · simp only [secondSymbolOfXY2, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma mixedDeriv_one_two_secondSymbolOf
    {N N1 Ny Nxy Ny2 Nxy2 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hNx : ∀ u v, HasDerivAt (fun t => N t v) (N1 u v) u)
    (hNy : ∀ u v, HasDerivAt (fun t => N u t) (Ny u v) v)
    (hN1y : ∀ u v, HasDerivAt (fun t => N1 u t) (Nxy u v) v)
    (hNyy : ∀ u v, HasDerivAt (fun t => Ny u t) (Ny2 u v) v)
    (hNxyy : ∀ u v, HasDerivAt (fun t => Nxy u t) (Nxy2 u v) v) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => secondSymbolOf N μ s t) x) y =
      secondSymbolOfXY2 N N1 Ny Nxy Ny2 Nxy2 μ x y := by
  have hx : (fun t => iteratedDeriv 1 (fun s => secondSymbolOf N μ s t) x) =
      (fun t => secondSymbolOfD1 N N1 μ x t) := by
    funext t
    exact congrFun (iteratedDeriv_one_secondSymbolOf hμ hNx t) x
  have hfirst : iteratedDeriv 1 (fun t => secondSymbolOfD1 N N1 μ x t) =
      (fun t => secondSymbolOfXY N N1 Ny Nxy μ x t) := by
    rw [iteratedDeriv_one]
    funext t
    exact (hasDerivAt_secondSymbolOfD1_y hμ x t (hNy x t) (hN1y x t)).deriv
  rw [hx, show 2 = 1 + 1 by norm_num, iteratedDeriv_succ, hfirst]
  exact (hasDerivAt_secondSymbolOfXY_y hμ x y (hNy x y) (hN1y x y)
    (hNyy x y) (hNxyy x y)).deriv

/-! ### Literal numerator derivatives -/

noncomputable def secondNumerator1Y1 (x y : ℝ) : ℂ :=
  (unitExp y * Complex.I) * (unitExp x + 1)
noncomputable def secondNumerator1Y2 (x y : ℝ) : ℂ :=
  -unitExp y * (unitExp x + 1)
noncomputable def secondNumerator1Y3 (x y : ℝ) : ℂ :=
  -(unitExp y * Complex.I) * (unitExp x + 1)
noncomputable def secondNumerator1XY (x y : ℝ) : ℂ :=
  -unitExp y * unitExp x
noncomputable def secondNumerator1X2Y (x y : ℝ) : ℂ :=
  -(unitExp y * Complex.I) * unitExp x
noncomputable def secondNumerator1XY2 (x y : ℝ) : ℂ :=
  -(unitExp y * Complex.I) * unitExp x

noncomputable def secondNumerator2Y1 (x y : ℝ) : ℂ :=
  -(unitExp x - 1) * (unitExp y * Complex.I)
noncomputable def secondNumerator2Y2 (x y : ℝ) : ℂ :=
  (unitExp x - 1) * unitExp y
noncomputable def secondNumerator2Y3 (x y : ℝ) : ℂ :=
  (unitExp x - 1) * (unitExp y * Complex.I)
noncomputable def secondNumerator2XY (x y : ℝ) : ℂ :=
  unitExp x * unitExp y
noncomputable def secondNumerator2X2Y (x y : ℝ) : ℂ :=
  unitExp x * (unitExp y * Complex.I)
noncomputable def secondNumerator2XY2 (x y : ℝ) : ℂ :=
  unitExp x * (unitExp y * Complex.I)

lemma hasDerivAt_secondNumerator1_y (x y : ℝ) :
    HasDerivAt (fun t => Transverse.A1 x t) (secondNumerator1Y1 x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).mul_const (unitExp x + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator1Y1 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1Y1 x t) (secondNumerator1Y2 x y) y := by
  have h := (hasDerivAt_unitExp y).mul_const Complex.I |>.mul_const (unitExp x + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [secondNumerator1Y2]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma hasDerivAt_secondNumerator1Y2 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1Y2 x t) (secondNumerator1Y3 x y) y := by
  have h := (hasDerivAt_unitExp y).neg.mul_const (unitExp x + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator1D1_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1D1 x t) (secondNumerator1XY x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).mul_const (unitExp x * Complex.I)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [secondNumerator1XY]
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_secondNumerator1D2_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1D2 x t) (secondNumerator1X2Y x y) y := by
  have h := ((hasDerivAt_unitExp y).sub_const 1).neg.mul_const (unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator1XY_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1XY x t) (secondNumerator1XY2 x y) y := by
  have h := (hasDerivAt_unitExp y).neg.mul_const (unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2_y (x y : ℝ) :
    HasDerivAt (fun t => Transverse.A2 x t) (secondNumerator2Y1 x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul (-(unitExp x - 1))
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2Y1 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2Y1 x t) (secondNumerator2Y2 x y) y := by
  have h := ((hasDerivAt_unitExp y).mul_const Complex.I).const_mul (-(unitExp x - 1))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [secondNumerator2Y2]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma hasDerivAt_secondNumerator2Y2 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2Y2 x t) (secondNumerator2Y3 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (unitExp x - 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2D1_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2D1 x t) (secondNumerator2XY x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul (-(unitExp x * Complex.I))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  simp only [secondNumerator2XY]
  ring_nf
  simp [Complex.I_sq]

lemma hasDerivAt_secondNumerator2D2_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2D2 x t) (secondNumerator2X2Y x y) y := by
  have h := ((hasDerivAt_unitExp y).add_const 1).const_mul (unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2XY_y (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2XY x t) (secondNumerator2XY2 x y) y := by
  have h := (hasDerivAt_unitExp y).const_mul (unitExp x)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

/-! The three exact mixed derivative identities for each literal component. -/

lemma mixedDeriv_one_one_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y =
      secondSymbolOfXY Transverse.A1 secondNumerator1D1 secondNumerator1Y1
        secondNumerator1XY μ x y := by
  exact mixedDeriv_one_one_secondSymbolOf hμ hasDerivAt_secondNumerator1
    hasDerivAt_secondNumerator1_y hasDerivAt_secondNumerator1D1_y x y

lemma mixedDeriv_two_one_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol1 μ s t) x) y =
      secondSymbolOfX2Y Transverse.A1 secondNumerator1D1 secondNumerator1D2
        secondNumerator1Y1 secondNumerator1XY secondNumerator1X2Y μ x y := by
  exact mixedDeriv_two_one_secondSymbolOf hμ hasDerivAt_secondNumerator1
    hasDerivAt_secondNumerator1D1 hasDerivAt_secondNumerator1_y
    hasDerivAt_secondNumerator1D1_y hasDerivAt_secondNumerator1D2_y x y

lemma mixedDeriv_one_two_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y =
      secondSymbolOfXY2 Transverse.A1 secondNumerator1D1 secondNumerator1Y1
        secondNumerator1XY secondNumerator1Y2 secondNumerator1XY2 μ x y := by
  exact mixedDeriv_one_two_secondSymbolOf hμ hasDerivAt_secondNumerator1
    hasDerivAt_secondNumerator1_y hasDerivAt_secondNumerator1D1_y
    hasDerivAt_secondNumerator1Y1 hasDerivAt_secondNumerator1XY_y x y

lemma mixedDeriv_one_one_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y =
      secondSymbolOfXY Transverse.A2 secondNumerator2D1 secondNumerator2Y1
        secondNumerator2XY μ x y := by
  exact mixedDeriv_one_one_secondSymbolOf hμ hasDerivAt_secondNumerator2
    hasDerivAt_secondNumerator2_y hasDerivAt_secondNumerator2D1_y x y

lemma mixedDeriv_two_one_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol2 μ s t) x) y =
      secondSymbolOfX2Y Transverse.A2 secondNumerator2D1 secondNumerator2D2
        secondNumerator2Y1 secondNumerator2XY secondNumerator2X2Y μ x y := by
  exact mixedDeriv_two_one_secondSymbolOf hμ hasDerivAt_secondNumerator2
    hasDerivAt_secondNumerator2D1 hasDerivAt_secondNumerator2_y
    hasDerivAt_secondNumerator2D1_y hasDerivAt_secondNumerator2D2_y x y

lemma mixedDeriv_one_two_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y =
      secondSymbolOfXY2 Transverse.A2 secondNumerator2D1 secondNumerator2Y1
        secondNumerator2XY secondNumerator2Y2 secondNumerator2XY2 μ x y := by
  exact mixedDeriv_one_two_secondSymbolOf hμ hasDerivAt_secondNumerator2
    hasDerivAt_secondNumerator2_y hasDerivAt_secondNumerator2D1_y
    hasDerivAt_secondNumerator2Y1 hasDerivAt_secondNumerator2XY_y x y

/-- The literal components are coordinate swaps up to the source sign. -/
lemma secondMassiveSymbol1_swap (μ x y : ℝ) :
    secondMassiveSymbol1 μ x y = -secondMassiveSymbol2 μ y x := by
  have hQ : massiveDenominator μ x y = massiveDenominator μ y x := by
    unfold massiveDenominator massiveLambda
    ring
  simp only [secondMassiveSymbol1, secondMassiveSymbol2, secondSymbolOf,
    Transverse.A1, Transverse.A2]
  rw [← hQ]
  ring

lemma secondMassiveSymbol2_swap (μ x y : ℝ) :
    secondMassiveSymbol2 μ x y = -secondMassiveSymbol1 μ y x := by
  rw [secondMassiveSymbol1_swap]
  simp

end
end MassiveMultiplier
end SquareIce
