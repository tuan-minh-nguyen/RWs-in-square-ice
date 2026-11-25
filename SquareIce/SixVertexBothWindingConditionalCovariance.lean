import SquareIce.SixVertexBothWindingIteratedConditioning

/-!
# Total covariance on the two fixed-east fibres

For two arbitrary real observables `F,G` of the three non-base normalized
heights, this module decomposes their globally centred covariance into the
average of the two fixed-east conditional covariances and the covariance of
the two conditional means.  Both fibres have mass `1/2`.  In particular, the
between-fibre term is one quarter of the product of the two conditional-mean
differences; this is not a product law for the original observables.

All expectations are on the literal uniform both-zero-winding two-torus.  The
companion client transports the formula to the horizontal zero-winding law
with its actual `Z6Vn` weight and evaluates nonzero finite examples.  No torus
limit, spatial independence or asymptotic covariance is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- An arbitrary real observable of the east, north and diagonal normalized
heights, viewed on the both-zero-winding two-torus. -/
def twoTorusHeightObservable (F : ℤ → ℤ → ℤ → ℝ)
    (ω : ZeroWindingEnvironment 2) : ℝ :=
  F (normalizedHeight (periodicLift ω.1) (1, 0))
    (normalizedHeight (periodicLift ω.1) (0, 1))
    (normalizedHeight (periodicLift ω.1) (1, 1))

/-- Global expectation of an arbitrary three-height observable. -/
def twoTorusHeightExpectation (F : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  ∫ ω : ZeroWindingEnvironment 2, twoTorusHeightObservable F ω
    ∂zeroWindingMeasure 2

/-- Conditional mean of an arbitrary observable on a fixed-east fibre. -/
def twoTorusEastConditionalMean (a : ℤ) (F : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastFibreExpectation a (F a)

/-- Conditional covariance of two arbitrary observables on one fixed-east
fibre.  Each observable is centred by its own conditional mean on that same
fibre, not by its global mean. -/
def twoTorusEastConditionalCovariance (a : ℤ)
    (F G : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastFibreExpectation a (fun c d =>
    (F a c d - twoTorusEastConditionalMean a F) *
      (G a c d - twoTorusEastConditionalMean a G))

private lemma globalCenteredPair_on_eastOne (F G : ℤ → ℤ → ℤ → ℝ) :
    twoTorusEastFibreExpectation 1 (fun c d =>
      (F 1 c d - twoTorusHeightExpectation F) *
        (G 1 c d - twoTorusHeightExpectation G)) =
      twoTorusEastConditionalCovariance 1 F G +
        (twoTorusEastConditionalMean 1 F - twoTorusHeightExpectation F) *
          (twoTorusEastConditionalMean 1 G - twoTorusHeightExpectation G) := by
  unfold twoTorusEastConditionalCovariance twoTorusEastConditionalMean
  simp only [twoTorusEastFibreExpectation_one]
  ring

private lemma globalCenteredPair_on_eastNegOne (F G : ℤ → ℤ → ℤ → ℝ) :
    twoTorusEastFibreExpectation (-1) (fun c d =>
      (F (-1) c d - twoTorusHeightExpectation F) *
        (G (-1) c d - twoTorusHeightExpectation G)) =
      twoTorusEastConditionalCovariance (-1) F G +
        (twoTorusEastConditionalMean (-1) F - twoTorusHeightExpectation F) *
          (twoTorusEastConditionalMean (-1) G - twoTorusHeightExpectation G) := by
  unfold twoTorusEastConditionalCovariance twoTorusEastConditionalMean
  simp only [twoTorusEastFibreExpectation_reversal,
    twoTorusEastFibreExpectation_one]
  ring

/-- **Iterated conditional covariance.**  For arbitrary observables `F,G`,
global covariance is the mass-weighted sum of the two within-fibre
covariances plus the two between-fibre terms.  The global means appear both
in the global centring and in the deviations of the conditional means. -/
theorem integral_twoTorusCenteredHeightPair_eq_within_add_between
    (F G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusHeightObservable F ω - twoTorusHeightExpectation F) *
        (twoTorusHeightObservable G ω - twoTorusHeightExpectation G)
      ∂zeroWindingMeasure 2) =
      (1 / 2 : ℝ) * twoTorusEastConditionalCovariance 1 F G +
        (1 / 2 : ℝ) * twoTorusEastConditionalCovariance (-1) F G +
        (1 / 2 : ℝ) *
          (twoTorusEastConditionalMean 1 F - twoTorusHeightExpectation F) *
          (twoTorusEastConditionalMean 1 G - twoTorusHeightExpectation G) +
        (1 / 2 : ℝ) *
          (twoTorusEastConditionalMean (-1) F - twoTorusHeightExpectation F) *
          (twoTorusEastConditionalMean (-1) G - twoTorusHeightExpectation G) := by
  have h := integral_twoTorusHeightTriple_eq_half_eastFibreExpectations
    (fun b c d =>
      (F b c d - twoTorusHeightExpectation F) *
        (G b c d - twoTorusHeightExpectation G))
  change (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusHeightObservable F ω - twoTorusHeightExpectation F) *
        (twoTorusHeightObservable G ω - twoTorusHeightExpectation G)
      ∂zeroWindingMeasure 2) = _ at h
  rw [h, globalCenteredPair_on_eastOne, globalCenteredPair_on_eastNegOne]
  ring

/-- The same total-covariance identity with the between-fibre contribution
expressed only by conditional-mean differences.  Since the two fibre masses
are `1/2`, its scalar factor is exactly `1/4`. -/
theorem integral_twoTorusCenteredHeightPair_eq_within_add_meanDifference
    (F G : ℤ → ℤ → ℤ → ℝ) :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusHeightObservable F ω - twoTorusHeightExpectation F) *
        (twoTorusHeightObservable G ω - twoTorusHeightExpectation G)
      ∂zeroWindingMeasure 2) =
      (1 / 2 : ℝ) * twoTorusEastConditionalCovariance 1 F G +
        (1 / 2 : ℝ) * twoTorusEastConditionalCovariance (-1) F G +
        (1 / 4 : ℝ) *
          (twoTorusEastConditionalMean 1 F -
            twoTorusEastConditionalMean (-1) F) *
          (twoTorusEastConditionalMean 1 G -
            twoTorusEastConditionalMean (-1) G) := by
  rw [integral_twoTorusCenteredHeightPair_eq_within_add_between]
  have hF : twoTorusHeightExpectation F =
      (1 / 2 : ℝ) * twoTorusEastConditionalMean 1 F +
        (1 / 2 : ℝ) * twoTorusEastConditionalMean (-1) F :=
    integral_twoTorusHeightTriple_eq_half_eastFibreExpectations F
  have hG : twoTorusHeightExpectation G =
      (1 / 2 : ℝ) * twoTorusEastConditionalMean 1 G +
        (1 / 2 : ℝ) * twoTorusEastConditionalMean (-1) G :=
    integral_twoTorusHeightTriple_eq_half_eastFibreExpectations G
  rw [hF, hG]
  ring

/-- Conditional centring really has zero conditional mean on each of the two
nonempty east fibres. -/
theorem twoTorusEastConditionalCentered_mean (a : ℤ)
    (ha : a = 1 ∨ a = -1) (F : ℤ → ℤ → ℤ → ℝ) :
    twoTorusEastFibreExpectation a (fun c d =>
      F a c d - twoTorusEastConditionalMean a F) = 0 := by
  rcases ha with rfl | rfl
  · unfold twoTorusEastConditionalMean
    simp only [twoTorusEastFibreExpectation_one]
    ring
  · unfold twoTorusEastConditionalMean
    simp only [twoTorusEastFibreExpectation_reversal,
      twoTorusEastFibreExpectation_one]
    ring

end

end SquareIce.TorusLimit
