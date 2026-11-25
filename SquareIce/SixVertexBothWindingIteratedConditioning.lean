import SquareIce.SixVertexBothWindingConditionalReversal

/-!
# Iterated conditioning on the two fixed-east fibres

The two nonzero east fibres of the both-zero-winding two-torus have mass
`1/2`.  This module reconstructs the expectation of an *arbitrary* observable
of all three non-base normalized heights from its two normalized fixed-east
fibre expectations.  The statement keeps the unnormalized fibre masses in a
separate identity and also gives the resulting explicit `1/2` weighting.

A second pair of identities applies the same tower to an arbitrary real test
function of the three globally centred heights.  The three subtracted means
remain the literal integrals under `zeroWindingMeasure 2`.  These are exact
finite-cylinder conditioning identities, not scalar covariance recalculations,
asymptotics, independence assertions or a Gibbs-law theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- The global three-height expectation is the sum of its two unnormalized
fixed-east fibre integrals.  This preserves the fibre integrals themselves,
before normalization by their masses. -/
theorem integral_twoTorusHeightTriple_eq_eastFibreIntegrals
    (G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      G (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
      ∂zeroWindingMeasure 2) =
      twoTorusEastFibreIntegral 1 (G 1) +
        twoTorusEastFibreIntegral (-1) (G (-1)) := by
  rw [integral_twoTorusHeightTriple, twoTorusEastFibreIntegral_one,
    twoTorusEastFibreIntegral_neg_one]
  ring

/-- **Iterated-conditioning tower.** Every arbitrary real observable of the
three heights is the actual fibre-mass-weighted sum of its two fixed-east
conditional expectations.  Both mass factors are retained explicitly. -/
theorem integral_twoTorusHeightTriple_eq_massWeighted_eastFibreExpectations
    (G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      G (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
      ∂zeroWindingMeasure 2) =
      twoTorusEastFibreIntegral 1 (fun _ _ => 1) *
          twoTorusEastFibreExpectation 1 (G 1) +
        twoTorusEastFibreIntegral (-1) (fun _ _ => 1) *
          twoTorusEastFibreExpectation (-1) (G (-1)) := by
  rw [integral_twoTorusHeightTriple, twoTorusEastFibreIntegral_one_mass,
    twoTorusEastFibreIntegral_neg_one_mass, twoTorusEastFibreExpectation_one]
  unfold twoTorusEastFibreExpectation
  rw [twoTorusEastFibreIntegral_neg_one, twoTorusEastFibreIntegral_neg_one_mass]
  ring

/-- The same arbitrary-observable tower with the two proved masses evaluated:
each fixed-east conditional law has coefficient `1/2`. -/
theorem integral_twoTorusHeightTriple_eq_half_eastFibreExpectations
    (G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      G (normalizedHeight (periodicLift ω.1) (1, 0))
        (normalizedHeight (periodicLift ω.1) (0, 1))
        (normalizedHeight (periodicLift ω.1) (1, 1))
      ∂zeroWindingMeasure 2) =
      (1 / 2 : ℝ) * twoTorusEastFibreExpectation 1 (G 1) +
        (1 / 2 : ℝ) * twoTorusEastFibreExpectation (-1) (G (-1)) := by
  rw [integral_twoTorusHeightTriple_eq_massWeighted_eastFibreExpectations,
    twoTorusEastFibreIntegral_one_mass, twoTorusEastFibreIntegral_neg_one_mass]

/-- The iterated-conditioning tower for an arbitrary test function of the
three *globally centred* heights.  The east, north and diagonal centring
integrals are the actual global means, and the east argument on the two fibres
is respectively `1 - E[b]` and `-1 - E[b]`; no conditional mean is substituted
for a global one. -/
theorem integral_twoTorusCenteredHeightTriple_eq_massWeighted_eastFibreExpectations
    (H : ℝ → ℝ → ℝ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      H (twoTorusEastHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
            ∂zeroWindingMeasure 2)
        (twoTorusNorthHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
            ∂zeroWindingMeasure 2)
        (twoTorusDiagonalHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
            ∂zeroWindingMeasure 2)
      ∂zeroWindingMeasure 2) =
      twoTorusEastFibreIntegral 1 (fun _ _ => 1) *
          twoTorusEastFibreExpectation 1 (fun c d =>
            H (1 - ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
                ∂zeroWindingMeasure 2)
              ((c : ℝ) - ∫ v : ZeroWindingEnvironment 2,
                twoTorusNorthHeight v.1 ∂zeroWindingMeasure 2)
              ((d : ℝ) - ∫ v : ZeroWindingEnvironment 2,
                twoTorusDiagonalHeight v.1 ∂zeroWindingMeasure 2)) +
        twoTorusEastFibreIntegral (-1) (fun _ _ => 1) *
          twoTorusEastFibreExpectation (-1) (fun c d =>
            H (-1 - ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
                ∂zeroWindingMeasure 2)
              ((c : ℝ) - ∫ v : ZeroWindingEnvironment 2,
                twoTorusNorthHeight v.1 ∂zeroWindingMeasure 2)
              ((d : ℝ) - ∫ v : ZeroWindingEnvironment 2,
                twoTorusDiagonalHeight v.1 ∂zeroWindingMeasure 2)) := by
  simpa only [twoTorusEastHeight, twoTorusNorthHeight, twoTorusDiagonalHeight,
    Int.cast_one, Int.cast_neg] using
    (integral_twoTorusHeightTriple_eq_massWeighted_eastFibreExpectations
      (fun b c d => H
        ((b : ℝ) - ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
          ∂zeroWindingMeasure 2)
        ((c : ℝ) - ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
          ∂zeroWindingMeasure 2)
        ((d : ℝ) - ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
          ∂zeroWindingMeasure 2)))

/-- Centred arbitrary-test-function tower with the two explicit fibre masses
`1/2`; all three literal global centring integrals are still present. -/
theorem integral_twoTorusCenteredHeightTriple_eq_half_eastFibreExpectations
    (H : ℝ → ℝ → ℝ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      H (twoTorusEastHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
            ∂zeroWindingMeasure 2)
        (twoTorusNorthHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
            ∂zeroWindingMeasure 2)
        (twoTorusDiagonalHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
            ∂zeroWindingMeasure 2)
      ∂zeroWindingMeasure 2) =
      (1 / 2 : ℝ) * twoTorusEastFibreExpectation 1 (fun c d =>
          H (1 - ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
              ∂zeroWindingMeasure 2)
            ((c : ℝ) - ∫ v : ZeroWindingEnvironment 2,
              twoTorusNorthHeight v.1 ∂zeroWindingMeasure 2)
            ((d : ℝ) - ∫ v : ZeroWindingEnvironment 2,
              twoTorusDiagonalHeight v.1 ∂zeroWindingMeasure 2)) +
        (1 / 2 : ℝ) * twoTorusEastFibreExpectation (-1) (fun c d =>
          H (-1 - ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
              ∂zeroWindingMeasure 2)
            ((c : ℝ) - ∫ v : ZeroWindingEnvironment 2,
              twoTorusNorthHeight v.1 ∂zeroWindingMeasure 2)
            ((d : ℝ) - ∫ v : ZeroWindingEnvironment 2,
              twoTorusDiagonalHeight v.1 ∂zeroWindingMeasure 2)) := by
  rw [integral_twoTorusCenteredHeightTriple_eq_massWeighted_eastFibreExpectations,
    twoTorusEastFibreIntegral_one_mass, twoTorusEastFibreIntegral_neg_one_mass]

end

end SquareIce.TorusLimit
