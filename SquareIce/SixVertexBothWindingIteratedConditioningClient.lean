import SquareIce.SixVertexBothWindingIteratedConditioning
import SquareIce.SixVertexBothWindingConditionalReversalClient

/-!
# Horizontal-sector client for the fixed-east conditioning tower

Every global expectation below is an integral against the actual horizontal
zero-winding law with the literal balanced-indicator `Z6Vn` density
`bothWindingHorizontalWeight 2`.  The previously proved bridge identifies this
with the both-zero-winding law.  The fixed-east masses and conditional
expectations are the horizontal ones from the conditional-reversal client, so
no separate product law is introduced.

The final numerical client evaluates a nonlinear test of all three globally
centred heights.  It is a finite two-torus computation, not an asymptotic,
translation-invariant or independent-coordinate statement.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- Expectation of an actual ice observable under the horizontal law with the
literal balanced/`Z6Vn` density selecting the both-zero-winding sector. -/
def twoTorusHorizontalExpectation (f : IceEnvironment 2 → ℝ) : ℝ :=
  ∫ ω : HorizontalZeroWindingEnvironment 2,
    bothWindingHorizontalWeight 2 ω * f ω.1 ∂horizontalZeroWindingMeasure 2

/-- The normalized horizontal expectation is exactly the corresponding
uniform both-zero-winding expectation, for every real observable. -/
theorem twoTorusHorizontalExpectation_eq (f : IceEnvironment 2 → ℝ) :
    twoTorusHorizontalExpectation f =
      ∫ ω : ZeroWindingEnvironment 2, f ω.1 ∂zeroWindingMeasure 2 := by
  unfold twoTorusHorizontalExpectation
  exact integral_bothWindingHorizontalWeight 2 (by decide) f

/-- Horizontal iterated-conditioning tower for an arbitrary function of all
three normalized heights.  Both the global observable and the two fibre laws
retain their horizontal measures and literal `Z6Vn` weight. -/
theorem twoTorusHorizontalHeightTriple_eq_massWeighted_eastFibreExpectations
    (G : ℤ → ℤ → ℤ → ℝ) :
    twoTorusHorizontalExpectation (fun x =>
      G (normalizedHeight (periodicLift x) (1, 0))
        (normalizedHeight (periodicLift x) (0, 1))
        (normalizedHeight (periodicLift x) (1, 1))) =
      twoTorusEastHorizontalFibreIntegral 1 (fun _ _ => 1) *
          twoTorusEastHorizontalFibreExpectation 1 (G 1) +
        twoTorusEastHorizontalFibreIntegral (-1) (fun _ _ => 1) *
          twoTorusEastHorizontalFibreExpectation (-1) (G (-1)) := by
  rw [twoTorusHorizontalExpectation_eq]
  simp only [twoTorusEastHorizontalFibreIntegral_eq,
    twoTorusEastHorizontalFibreExpectation_eq]
  exact integral_twoTorusHeightTriple_eq_massWeighted_eastFibreExpectations G

/-- The horizontal tower after evaluating the two actual fibre masses as
`1/2`. -/
theorem twoTorusHorizontalHeightTriple_eq_half_eastFibreExpectations
    (G : ℤ → ℤ → ℤ → ℝ) :
    twoTorusHorizontalExpectation (fun x =>
      G (normalizedHeight (periodicLift x) (1, 0))
        (normalizedHeight (periodicLift x) (0, 1))
        (normalizedHeight (periodicLift x) (1, 1))) =
      (1 / 2 : ℝ) * twoTorusEastHorizontalFibreExpectation 1 (G 1) +
        (1 / 2 : ℝ) * twoTorusEastHorizontalFibreExpectation (-1) (G (-1)) := by
  rw [twoTorusHorizontalHeightTriple_eq_massWeighted_eastFibreExpectations,
    twoTorusEastHorizontalFibreIntegral_one_mass,
    twoTorusEastHorizontalFibreIntegral_eq, twoTorusEastFibreIntegral_neg_one_mass]

/-- Horizontal iterated conditioning for an arbitrary real test function of
the three globally centred heights.  All three subtracted means are themselves
horizontal `Z6Vn`-weighted expectations, not unconditional scalar constants
inserted after the fact. -/
theorem twoTorusHorizontalCenteredHeightTriple_eq_massWeighted_eastFibreExpectations
    (H : ℝ → ℝ → ℝ → ℝ) :
    twoTorusHorizontalExpectation (fun x =>
      H (twoTorusEastHeight x - twoTorusHorizontalExpectation twoTorusEastHeight)
        (twoTorusNorthHeight x - twoTorusHorizontalExpectation twoTorusNorthHeight)
        (twoTorusDiagonalHeight x -
          twoTorusHorizontalExpectation twoTorusDiagonalHeight)) =
      twoTorusEastHorizontalFibreIntegral 1 (fun _ _ => 1) *
          twoTorusEastHorizontalFibreExpectation 1 (fun c d =>
            H (1 - twoTorusHorizontalExpectation twoTorusEastHeight)
              ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight)
              ((d : ℝ) - twoTorusHorizontalExpectation twoTorusDiagonalHeight)) +
        twoTorusEastHorizontalFibreIntegral (-1) (fun _ _ => 1) *
          twoTorusEastHorizontalFibreExpectation (-1) (fun c d =>
            H (-1 - twoTorusHorizontalExpectation twoTorusEastHeight)
              ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight)
              ((d : ℝ) - twoTorusHorizontalExpectation twoTorusDiagonalHeight)) := by
  simp only [twoTorusHorizontalExpectation_eq,
    twoTorusEastHorizontalFibreIntegral_eq,
    twoTorusEastHorizontalFibreExpectation_eq]
  exact integral_twoTorusCenteredHeightTriple_eq_massWeighted_eastFibreExpectations H

/-- The horizontal centred arbitrary-test-function tower with the two fibre
masses evaluated as `1/2`, retaining all horizontal centring integrals. -/
theorem twoTorusHorizontalCenteredHeightTriple_eq_half_eastFibreExpectations
    (H : ℝ → ℝ → ℝ → ℝ) :
    twoTorusHorizontalExpectation (fun x =>
      H (twoTorusEastHeight x - twoTorusHorizontalExpectation twoTorusEastHeight)
        (twoTorusNorthHeight x - twoTorusHorizontalExpectation twoTorusNorthHeight)
        (twoTorusDiagonalHeight x -
          twoTorusHorizontalExpectation twoTorusDiagonalHeight)) =
      (1 / 2 : ℝ) * twoTorusEastHorizontalFibreExpectation 1 (fun c d =>
          H (1 - twoTorusHorizontalExpectation twoTorusEastHeight)
            ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight)
            ((d : ℝ) - twoTorusHorizontalExpectation twoTorusDiagonalHeight)) +
        (1 / 2 : ℝ) * twoTorusEastHorizontalFibreExpectation (-1) (fun c d =>
          H (-1 - twoTorusHorizontalExpectation twoTorusEastHeight)
            ((c : ℝ) - twoTorusHorizontalExpectation twoTorusNorthHeight)
            ((d : ℝ) - twoTorusHorizontalExpectation twoTorusDiagonalHeight)) := by
  rw [twoTorusHorizontalCenteredHeightTriple_eq_massWeighted_eastFibreExpectations,
    twoTorusEastHorizontalFibreIntegral_one_mass,
    twoTorusEastHorizontalFibreIntegral_eq, twoTorusEastFibreIntegral_neg_one_mass]

/-- The horizontal global east mean, evaluated through the actual bridge. -/
theorem twoTorusHorizontalExpectation_eastHeight :
    twoTorusHorizontalExpectation twoTorusEastHeight = 0 := by
  rw [twoTorusHorizontalExpectation_eq]
  exact twoTorusEastHeight_mean

/-- The horizontal global north mean, evaluated through the actual bridge. -/
theorem twoTorusHorizontalExpectation_northHeight :
    twoTorusHorizontalExpectation twoTorusNorthHeight = 0 := by
  rw [twoTorusHorizontalExpectation_eq]
  exact twoTorusNorthHeight_mean

/-- The horizontal global diagonal mean, evaluated through the actual bridge. -/
theorem twoTorusHorizontalExpectation_diagonalHeight :
    twoTorusHorizontalExpectation twoTorusDiagonalHeight = 0 := by
  rw [twoTorusHorizontalExpectation_eq]
  exact twoTorusDiagonalHeight_mean

/-- A nonlinear real test involving all three centred coordinates. -/
def twoTorusCenteredQuadraticTest (x y z : ℝ) : ℝ :=
  (x - y) ^ 2 + x * z

/-- A substantive numerical client: the horizontal expectation of the centred
nonlinear test is reconstructed from the two east fibres and equals `2`.
This uses the arbitrary-test-function tower, not a postulated covariance or an
independent-coordinate calculation. -/
theorem twoTorusHorizontalCenteredQuadraticTest_expectation :
    twoTorusHorizontalExpectation (fun x =>
      twoTorusCenteredQuadraticTest
        (twoTorusEastHeight x - twoTorusHorizontalExpectation twoTorusEastHeight)
        (twoTorusNorthHeight x - twoTorusHorizontalExpectation twoTorusNorthHeight)
        (twoTorusDiagonalHeight x -
          twoTorusHorizontalExpectation twoTorusDiagonalHeight)) = 2 := by
  rw [twoTorusHorizontalCenteredHeightTriple_eq_half_eastFibreExpectations,
    twoTorusHorizontalExpectation_eastHeight,
    twoTorusHorizontalExpectation_northHeight,
    twoTorusHorizontalExpectation_diagonalHeight]
  simp only [sub_zero]
  simp only [twoTorusEastHorizontalFibreExpectation_eq]
  rw [twoTorusEastFibreExpectation_reversal, twoTorusEastFibreExpectation_one,
    twoTorusEastFibreExpectation_one]
  norm_num [twoTorusCenteredQuadraticTest]

end

end SquareIce.TorusLimit
