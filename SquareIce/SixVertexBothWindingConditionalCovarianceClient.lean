import SquareIce.SixVertexBothWindingConditionalCovariance
import SquareIce.SixVertexBothWindingIteratedConditioningClient

/-!
# Horizontal and numerical clients for total covariance

The arbitrary two-observable covariance decomposition is transported through
the actual horizontal-zero-winding/`Z6Vn` bridge.  The finite tests separate
within-fibre and between-fibre contributions.  North/diagonal has respective
contributions `4/9` and `2/9`; east/north has `0` and `1/3`.  These are
nonconstant computations on the six-state two-torus, not independence or
asymptotic covariance claims.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- The east coordinate as an arbitrary three-height observable. -/
def twoTorusEastTest : ℤ → ℤ → ℤ → ℝ := fun b _c _d => (b : ℝ)

/-- The north coordinate as an arbitrary three-height observable. -/
def twoTorusNorthTest : ℤ → ℤ → ℤ → ℝ := fun _b c _d => (c : ℝ)

/-- The diagonal coordinate as an arbitrary three-height observable. -/
def twoTorusDiagonalTest : ℤ → ℤ → ℤ → ℝ := fun _b _c d => (d : ℝ)

/-- An arbitrary three-height observable on an actual horizontal-sector
configuration, before application of the source `Z6Vn` weight. -/
def twoTorusHorizontalHeightObservable (F : ℤ → ℤ → ℤ → ℝ)
    (x : IceEnvironment 2) : ℝ :=
  F (normalizedHeight (periodicLift x) (1, 0))
    (normalizedHeight (periodicLift x) (0, 1))
    (normalizedHeight (periodicLift x) (1, 1))

/-- Global horizontal expectation with the actual balanced/`Z6Vn` weight. -/
def twoTorusHorizontalHeightExpectation (F : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  twoTorusHorizontalExpectation (twoTorusHorizontalHeightObservable F)

/-- Fixed-east conditional mean under the horizontal `Z6Vn`-weighted law. -/
def twoTorusEastHorizontalConditionalMean (a : ℤ)
    (F : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastHorizontalFibreExpectation a (F a)

/-- Fixed-east conditional covariance under the horizontal `Z6Vn`-weighted
law, with both observables centred by their conditional means. -/
def twoTorusEastHorizontalConditionalCovariance (a : ℤ)
    (F G : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  twoTorusEastHorizontalFibreExpectation a (fun c d =>
    (F a c d - twoTorusEastHorizontalConditionalMean a F) *
      (G a c d - twoTorusEastHorizontalConditionalMean a G))

/-- Horizontal iterated conditional covariance for two arbitrary observables.
The left side retains the actual global horizontal means; the right side has
both within-fibre covariances and the exact `1/4` mean-difference term. -/
theorem twoTorusHorizontalCenteredHeightPair_eq_within_add_meanDifference
    (F G : ℤ → ℤ → ℤ → ℝ) :
    twoTorusHorizontalExpectation (fun x =>
      (twoTorusHorizontalHeightObservable F x -
        twoTorusHorizontalHeightExpectation F) *
      (twoTorusHorizontalHeightObservable G x -
        twoTorusHorizontalHeightExpectation G)) =
      (1 / 2 : ℝ) * twoTorusEastHorizontalConditionalCovariance 1 F G +
        (1 / 2 : ℝ) * twoTorusEastHorizontalConditionalCovariance (-1) F G +
        (1 / 4 : ℝ) *
          (twoTorusEastHorizontalConditionalMean 1 F -
            twoTorusEastHorizontalConditionalMean (-1) F) *
          (twoTorusEastHorizontalConditionalMean 1 G -
            twoTorusEastHorizontalConditionalMean (-1) G) := by
  simpa only [twoTorusHorizontalHeightExpectation,
    twoTorusHorizontalExpectation_eq, twoTorusHorizontalHeightObservable,
    twoTorusEastHorizontalConditionalCovariance,
    twoTorusEastHorizontalConditionalMean,
    twoTorusEastHorizontalFibreExpectation_eq,
    twoTorusEastConditionalCovariance, twoTorusEastConditionalMean,
    twoTorusHeightExpectation, twoTorusHeightObservable] using
    (integral_twoTorusCenteredHeightPair_eq_within_add_meanDifference F G)

/-- The global east test has its actual mean zero. -/
theorem twoTorusHeightExpectation_eastTest :
    twoTorusHeightExpectation twoTorusEastTest = 0 := by
  simpa only [twoTorusHeightExpectation, twoTorusHeightObservable,
    twoTorusEastTest, twoTorusEastHeight] using twoTorusEastHeight_mean

/-- The global north test has its actual mean zero. -/
theorem twoTorusHeightExpectation_northTest :
    twoTorusHeightExpectation twoTorusNorthTest = 0 := by
  simpa only [twoTorusHeightExpectation, twoTorusHeightObservable,
    twoTorusNorthTest, twoTorusNorthHeight] using twoTorusNorthHeight_mean

/-- The global diagonal test has its actual mean zero. -/
theorem twoTorusHeightExpectation_diagonalTest :
    twoTorusHeightExpectation twoTorusDiagonalTest = 0 := by
  simpa only [twoTorusHeightExpectation, twoTorusHeightObservable,
    twoTorusDiagonalTest, twoTorusDiagonalHeight] using
    twoTorusDiagonalHeight_mean

/-- East conditional means on the two fibres are `1` and `-1`. -/
theorem twoTorusEastConditionalMean_eastTest_one :
    twoTorusEastConditionalMean 1 twoTorusEastTest = 1 := by
  norm_num [twoTorusEastConditionalMean, twoTorusEastTest,
    twoTorusEastFibreExpectation_one]

/-- The opposite east conditional mean, computed from the six-state fibre. -/
theorem twoTorusEastConditionalMean_eastTest_neg_one :
    twoTorusEastConditionalMean (-1) twoTorusEastTest = -1 := by
  norm_num [twoTorusEastConditionalMean, twoTorusEastTest,
    twoTorusEastFibreExpectation_reversal, twoTorusEastFibreExpectation_one]

/-- North conditional means on the east-one fibre. -/
theorem twoTorusEastConditionalMean_northTest_one :
    twoTorusEastConditionalMean 1 twoTorusNorthTest = 1 / 3 := by
  norm_num [twoTorusEastConditionalMean, twoTorusNorthTest,
    twoTorusEastFibreExpectation_one]

/-- North conditional means on the east-minus-one fibre. -/
theorem twoTorusEastConditionalMean_northTest_neg_one :
    twoTorusEastConditionalMean (-1) twoTorusNorthTest = -1 / 3 := by
  norm_num [twoTorusEastConditionalMean, twoTorusNorthTest,
    twoTorusEastFibreExpectation_reversal, twoTorusEastFibreExpectation_one]

/-- Diagonal conditional means on the east-one fibre. -/
theorem twoTorusEastConditionalMean_diagonalTest_one :
    twoTorusEastConditionalMean 1 twoTorusDiagonalTest = 2 / 3 := by
  norm_num [twoTorusEastConditionalMean, twoTorusDiagonalTest,
    twoTorusEastFibreExpectation_one]

/-- Diagonal conditional means on the east-minus-one fibre. -/
theorem twoTorusEastConditionalMean_diagonalTest_neg_one :
    twoTorusEastConditionalMean (-1) twoTorusDiagonalTest = -2 / 3 := by
  norm_num [twoTorusEastConditionalMean, twoTorusDiagonalTest,
    twoTorusEastFibreExpectation_reversal, twoTorusEastFibreExpectation_one]

/-- The east/north conditional covariance vanishes on east one because east is
constant on that fibre. -/
theorem twoTorusEastConditionalCovariance_eastNorth_one :
    twoTorusEastConditionalCovariance 1 twoTorusEastTest twoTorusNorthTest = 0 := by
  norm_num [twoTorusEastConditionalCovariance, twoTorusEastConditionalMean,
    twoTorusEastTest, twoTorusNorthTest, twoTorusEastFibreExpectation_one]

/-- The east/north conditional covariance also vanishes on the opposite fibre. -/
theorem twoTorusEastConditionalCovariance_eastNorth_neg_one :
    twoTorusEastConditionalCovariance (-1) twoTorusEastTest twoTorusNorthTest = 0 := by
  norm_num [twoTorusEastConditionalCovariance, twoTorusEastConditionalMean,
    twoTorusEastTest, twoTorusNorthTest, twoTorusEastFibreExpectation_reversal,
    twoTorusEastFibreExpectation_one]

/-- North/diagonal within-fibre covariance on east one. -/
theorem twoTorusEastConditionalCovariance_northDiagonal_one :
    twoTorusEastConditionalCovariance 1 twoTorusNorthTest twoTorusDiagonalTest =
      4 / 9 := by
  norm_num [twoTorusEastConditionalCovariance, twoTorusEastConditionalMean,
    twoTorusNorthTest, twoTorusDiagonalTest, twoTorusEastFibreExpectation_one]

/-- North/diagonal within-fibre covariance on east minus one. -/
theorem twoTorusEastConditionalCovariance_northDiagonal_neg_one :
    twoTorusEastConditionalCovariance (-1) twoTorusNorthTest twoTorusDiagonalTest =
      4 / 9 := by
  norm_num [twoTorusEastConditionalCovariance, twoTorusEastConditionalMean,
    twoTorusNorthTest, twoTorusDiagonalTest,
    twoTorusEastFibreExpectation_reversal, twoTorusEastFibreExpectation_one]

/-- The total within-fibre north/diagonal contribution is `4/9`. -/
theorem twoTorusNorthDiagonal_withinContribution :
    (1 / 2 : ℝ) *
        twoTorusEastConditionalCovariance 1 twoTorusNorthTest twoTorusDiagonalTest +
      (1 / 2 : ℝ) *
        twoTorusEastConditionalCovariance (-1) twoTorusNorthTest twoTorusDiagonalTest =
      4 / 9 := by
  rw [twoTorusEastConditionalCovariance_northDiagonal_one,
    twoTorusEastConditionalCovariance_northDiagonal_neg_one]
  norm_num

/-- The between-fibre north/diagonal contribution is separately `2/9`. -/
theorem twoTorusNorthDiagonal_betweenContribution :
    (1 / 4 : ℝ) *
      (twoTorusEastConditionalMean 1 twoTorusNorthTest -
        twoTorusEastConditionalMean (-1) twoTorusNorthTest) *
      (twoTorusEastConditionalMean 1 twoTorusDiagonalTest -
        twoTorusEastConditionalMean (-1) twoTorusDiagonalTest) = 2 / 9 := by
  rw [twoTorusEastConditionalMean_northTest_one,
    twoTorusEastConditionalMean_northTest_neg_one,
    twoTorusEastConditionalMean_diagonalTest_one,
    twoTorusEastConditionalMean_diagonalTest_neg_one]
  norm_num

/-- The arbitrary-observable decomposition gives north/diagonal covariance as
`4/9 + 2/9 = 2/3`, with both actual global means still in the integrand. -/
theorem twoTorusNorthDiagonal_totalCovariance_decomposed :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusHeightObservable twoTorusNorthTest ω -
        twoTorusHeightExpectation twoTorusNorthTest) *
      (twoTorusHeightObservable twoTorusDiagonalTest ω -
        twoTorusHeightExpectation twoTorusDiagonalTest)
      ∂zeroWindingMeasure 2) = 4 / 9 + 2 / 9 := by
  rw [integral_twoTorusCenteredHeightPair_eq_within_add_meanDifference,
    twoTorusEastConditionalCovariance_northDiagonal_one,
    twoTorusEastConditionalCovariance_northDiagonal_neg_one,
    twoTorusEastConditionalMean_northTest_one,
    twoTorusEastConditionalMean_northTest_neg_one,
    twoTorusEastConditionalMean_diagonalTest_one,
    twoTorusEastConditionalMean_diagonalTest_neg_one]
  norm_num

/-- East/north has zero total within-fibre contribution. -/
theorem twoTorusEastNorth_withinContribution :
    (1 / 2 : ℝ) *
        twoTorusEastConditionalCovariance 1 twoTorusEastTest twoTorusNorthTest +
      (1 / 2 : ℝ) *
        twoTorusEastConditionalCovariance (-1) twoTorusEastTest twoTorusNorthTest =
      0 := by
  rw [twoTorusEastConditionalCovariance_eastNorth_one,
    twoTorusEastConditionalCovariance_eastNorth_neg_one]
  norm_num

/-- East/north covariance comes entirely from the between-fibre term `1/3`. -/
theorem twoTorusEastNorth_betweenContribution :
    (1 / 4 : ℝ) *
      (twoTorusEastConditionalMean 1 twoTorusEastTest -
        twoTorusEastConditionalMean (-1) twoTorusEastTest) *
      (twoTorusEastConditionalMean 1 twoTorusNorthTest -
        twoTorusEastConditionalMean (-1) twoTorusNorthTest) = 1 / 3 := by
  rw [twoTorusEastConditionalMean_eastTest_one,
    twoTorusEastConditionalMean_eastTest_neg_one,
    twoTorusEastConditionalMean_northTest_one,
    twoTorusEastConditionalMean_northTest_neg_one]
  norm_num

/-- The east/north global covariance is `0 + 1/3 = 1/3`. -/
theorem twoTorusEastNorth_totalCovariance_decomposed :
    (∫ ω : ZeroWindingEnvironment 2,
      (twoTorusHeightObservable twoTorusEastTest ω -
        twoTorusHeightExpectation twoTorusEastTest) *
      (twoTorusHeightObservable twoTorusNorthTest ω -
        twoTorusHeightExpectation twoTorusNorthTest)
      ∂zeroWindingMeasure 2) = 0 + 1 / 3 := by
  rw [integral_twoTorusCenteredHeightPair_eq_within_add_meanDifference,
    twoTorusEastConditionalCovariance_eastNorth_one,
    twoTorusEastConditionalCovariance_eastNorth_neg_one,
    twoTorusEastConditionalMean_eastTest_one,
    twoTorusEastConditionalMean_eastTest_neg_one,
    twoTorusEastConditionalMean_northTest_one,
    twoTorusEastConditionalMean_northTest_neg_one]
  norm_num

/-- The same nonzero north/diagonal value under the horizontal law. -/
theorem twoTorusHorizontalNorthDiagonal_totalCovariance_decomposed :
    twoTorusHorizontalExpectation (fun x =>
      (twoTorusHorizontalHeightObservable twoTorusNorthTest x -
        twoTorusHorizontalHeightExpectation twoTorusNorthTest) *
      (twoTorusHorizontalHeightObservable twoTorusDiagonalTest x -
        twoTorusHorizontalHeightExpectation twoTorusDiagonalTest)) = 2 / 3 := by
  rw [twoTorusHorizontalCenteredHeightPair_eq_within_add_meanDifference]
  simp only [twoTorusEastHorizontalConditionalCovariance,
    twoTorusEastHorizontalConditionalMean,
    twoTorusEastHorizontalFibreExpectation_eq]
  change (1 / 2 : ℝ) *
      twoTorusEastConditionalCovariance 1 twoTorusNorthTest twoTorusDiagonalTest +
    (1 / 2 : ℝ) *
      twoTorusEastConditionalCovariance (-1) twoTorusNorthTest twoTorusDiagonalTest +
    (1 / 4 : ℝ) *
      (twoTorusEastConditionalMean 1 twoTorusNorthTest -
        twoTorusEastConditionalMean (-1) twoTorusNorthTest) *
      (twoTorusEastConditionalMean 1 twoTorusDiagonalTest -
        twoTorusEastConditionalMean (-1) twoTorusDiagonalTest) = 2 / 3
  rw [twoTorusEastConditionalCovariance_northDiagonal_one,
    twoTorusEastConditionalCovariance_northDiagonal_neg_one,
    twoTorusEastConditionalMean_northTest_one,
    twoTorusEastConditionalMean_northTest_neg_one,
    twoTorusEastConditionalMean_diagonalTest_one,
    twoTorusEastConditionalMean_diagonalTest_neg_one]
  norm_num

/-- Fully unfolded horizontal client: the integral literally contains the
balanced-indicator/`Z6Vn` density and the horizontal-zero-winding measure. -/
theorem twoTorusHorizontalNorthDiagonal_rawWeighted_covariance :
    (∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        ((twoTorusNorthHeight ω.1 -
          twoTorusHorizontalHeightExpectation twoTorusNorthTest) *
         (twoTorusDiagonalHeight ω.1 -
          twoTorusHorizontalHeightExpectation twoTorusDiagonalTest))
      ∂horizontalZeroWindingMeasure 2) = 2 / 3 := by
  exact twoTorusHorizontalNorthDiagonal_totalCovariance_decomposed

end

end SquareIce.TorusLimit
