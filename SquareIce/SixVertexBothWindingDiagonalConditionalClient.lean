import SquareIce.SixVertexBothWindingDiagonalConditional
import SquareIce.SixVertexBothWindingIteratedConditioningClient

/-!
# Horizontal and numerical clients for diagonal conditioning

Every horizontal expectation below uses the actual horizontal-zero-winding
measure and the literal balanced-indicator/`Z6Vn` weight. The bridge to the
uniform both-zero-winding law is the already proved observable-level identity.

The numerical clients give a mixed-sign point event probability `1/4`, an east
point marginal `1/2`, and a nonzero sum of globally centred squares `2` on the
zero-diagonal fibre. They exercise the actual four-state conditional law; no
unconditional or spatial independence is claimed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- Unnormalized fixed-diagonal fibre expectation in the horizontal sector,
with the literal balanced/`Z6Vn` weight supplied by
`twoTorusHorizontalExpectation`. -/
def twoTorusDiagonalHorizontalFibreIntegral (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  twoTorusHorizontalExpectation (fun x =>
    if normalizedHeight (periodicLift x) (1, 1) = a then
      F (normalizedHeight (periodicLift x) (1, 0))
        (normalizedHeight (periodicLift x) (0, 1))
    else 0)

/-- Fixed-diagonal conditional expectation in the horizontal sector,
normalized by the actual mass of the same fibre. -/
def twoTorusDiagonalHorizontalFibreExpectation (a : ℤ) (F : ℤ → ℤ → ℝ) : ℝ :=
  twoTorusDiagonalHorizontalFibreIntegral a F /
    twoTorusDiagonalHorizontalFibreIntegral a (fun _ _ => 1)

/-- Observable-level transport of every horizontal diagonal-fibre integral to
the uniform both-zero-winding integral. -/
theorem twoTorusDiagonalHorizontalFibreIntegral_eq (a : ℤ) (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalHorizontalFibreIntegral a F =
      twoTorusDiagonalFibreIntegral a F := by
  unfold twoTorusDiagonalHorizontalFibreIntegral twoTorusDiagonalFibreIntegral
  exact twoTorusHorizontalExpectation_eq _

/-- Observable-level transport of the normalized horizontal conditional law. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_eq (a : ℤ) (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalHorizontalFibreExpectation a F =
      twoTorusDiagonalFibreExpectation a F := by
  unfold twoTorusDiagonalHorizontalFibreExpectation twoTorusDiagonalFibreExpectation
  rw [twoTorusDiagonalHorizontalFibreIntegral_eq,
    twoTorusDiagonalHorizontalFibreIntegral_eq]

/-- The actual horizontal `Z6Vn`-weighted probability of diagonal height zero
is `2/3`. -/
theorem twoTorusDiagonalHorizontalFibreIntegral_zero_mass :
    twoTorusDiagonalHorizontalFibreIntegral 0 (fun _ _ => (1 : ℝ)) = 2 / 3 := by
  rw [twoTorusDiagonalHorizontalFibreIntegral_eq,
    twoTorusDiagonalFibreIntegral_zero_mass]

/-- The horizontal conditional law on diagonal zero also gives each of the
four east/north sign pairs weight `1/4`. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero (F : ℤ → ℤ → ℝ) :
    twoTorusDiagonalHorizontalFibreExpectation 0 F =
      (F 1 1 + F (-1) (-1) + F 1 (-1) + F (-1) 1) / 4 := by
  rw [twoTorusDiagonalHorizontalFibreExpectation_eq,
    twoTorusDiagonalFibreExpectation_zero]

/-- The arbitrary-product factorization transported to the horizontal sector.
This remains conditional on the diagonal-zero observation. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_mul (f g : ℤ → ℝ) :
    twoTorusDiagonalHorizontalFibreExpectation 0 (fun b c => f b * g c) =
      twoTorusDiagonalHorizontalFibreExpectation 0 (fun b _c => f b) *
        twoTorusDiagonalHorizontalFibreExpectation 0 (fun _b c => g c) := by
  simp only [twoTorusDiagonalHorizontalFibreExpectation_eq]
  exact twoTorusDiagonalFibreExpectation_zero_mul f g

/-- A mixed-sign point event has nonzero horizontal conditional probability
`1/4`; it is one of the four actual zero-diagonal configurations. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_mixedSignPoint :
    twoTorusDiagonalHorizontalFibreExpectation 0 (fun b c =>
      if b = 1 ∧ c = -1 then (1 : ℝ) else 0) = 1 / 4 := by
  rw [twoTorusDiagonalHorizontalFibreExpectation_zero]
  norm_num

/-- The corresponding east-one conditional marginal has probability `1/2`,
so the point-event computation is not a degenerate marginal calculation. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_eastPoint :
    twoTorusDiagonalHorizontalFibreExpectation 0 (fun b _c =>
      if b = 1 then (1 : ℝ) else 0) = 1 / 2 := by
  rw [twoTorusDiagonalHorizontalFibreExpectation_zero]
  norm_num

/-- The conditional mean of the product of the two *globally centred* heights
is zero on diagonal zero. Both subtracted means are the literal horizontal
`Z6Vn`-weighted expectations, not inserted conditional means. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_globalCenteredPair :
    twoTorusDiagonalHorizontalFibreExpectation 0 (fun b c =>
      ((b : ℝ) - twoTorusHorizontalExpectation twoTorusEastHeight) *
      ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight)) = 0 := by
  rw [twoTorusHorizontalExpectation_eastHeight,
    twoTorusHorizontalExpectation_northHeight]
  norm_num [twoTorusDiagonalHorizontalFibreExpectation_zero]

/-- Nonzero second-moment client with the actual global horizontal centring:
on diagonal zero, the sum of squared centred east and north heights is `2`. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_globalCenteredSquares :
    twoTorusDiagonalHorizontalFibreExpectation 0 (fun b c =>
      ((b : ℝ) - twoTorusHorizontalExpectation twoTorusEastHeight) ^ 2 +
      ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight) ^ 2) = 2 := by
  rw [twoTorusHorizontalExpectation_eastHeight,
    twoTorusHorizontalExpectation_northHeight]
  norm_num [twoTorusDiagonalHorizontalFibreExpectation_zero]

/-- Fully unfolded horizontal product-law statement. Every integral is over
`HorizontalZeroWindingEnvironment 2`, every density is literally
`bothWindingHorizontalWeight 2`, and every conditional denominator is the
integral of the diagonal-zero indicator with that same density. -/
theorem twoTorusDiagonalHorizontalFibreExpectation_zero_rawWeighted_mul
    (f g : ℤ → ℝ) :
    (∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then
          f (normalizedHeight (periodicLift ω.1) (1, 0)) *
            g (normalizedHeight (periodicLift ω.1) (0, 1))
        else 0) ∂horizontalZeroWindingMeasure 2) /
      (∫ ω : HorizontalZeroWindingEnvironment 2,
        bothWindingHorizontalWeight 2 ω *
          (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then 1 else 0)
        ∂horizontalZeroWindingMeasure 2) =
    ((∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then
          f (normalizedHeight (periodicLift ω.1) (1, 0)) else 0)
      ∂horizontalZeroWindingMeasure 2) /
      (∫ ω : HorizontalZeroWindingEnvironment 2,
        bothWindingHorizontalWeight 2 ω *
          (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then 1 else 0)
        ∂horizontalZeroWindingMeasure 2)) *
    ((∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then
          g (normalizedHeight (periodicLift ω.1) (0, 1)) else 0)
      ∂horizontalZeroWindingMeasure 2) /
      (∫ ω : HorizontalZeroWindingEnvironment 2,
        bothWindingHorizontalWeight 2 ω *
          (if normalizedHeight (periodicLift ω.1) (1, 1) = 0 then 1 else 0)
        ∂horizontalZeroWindingMeasure 2)) := by
  exact twoTorusDiagonalHorizontalFibreExpectation_zero_mul f g

end

end SquareIce.TorusLimit
