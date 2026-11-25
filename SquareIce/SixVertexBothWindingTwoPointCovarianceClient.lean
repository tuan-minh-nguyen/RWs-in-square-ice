import SquareIce.SixVertexBothWindingTwoPointCovariance

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.Environment.Torus.SixVertexWindingDictionary
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.TorusLimit

noncomputable section

open Classical

/-- A separately named size-two horizontal-sector witness for this client. -/
noncomputable instance horizontalZeroWinding_two_nonempty_covariance_client :
    Nonempty (HorizontalZeroWindingEnvironment 2) := by
  simpa using horizontalZeroWindingPositiveEvenNonempty 0

/-- The exact east/north covariance is also obtained from the horizontal law
with its literal balanced-indicator `Z6Vn` density. -/
theorem twoTorusEastNorth_horizontal_covariance :
    (∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        ((twoTorusEastHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
            ∂zeroWindingMeasure 2) *
         (twoTorusNorthHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
            ∂zeroWindingMeasure 2))
      ∂horizontalZeroWindingMeasure 2) = 1 / 3 := by
  rw [integral_bothWindingHorizontalWeight 2 (by decide)
    (fun x => (twoTorusEastHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
        ∂zeroWindingMeasure 2) *
      (twoTorusNorthHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
        ∂zeroWindingMeasure 2))]
  exact twoTorusEastNorth_covariance

/-- The east/diagonal covariance through the same actual horizontal-sector
conditioning, retaining the source normalizer and balanced indicator. -/
theorem twoTorusEastDiagonal_horizontal_covariance :
    (∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        ((twoTorusEastHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
            ∂zeroWindingMeasure 2) *
         (twoTorusDiagonalHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
            ∂zeroWindingMeasure 2))
      ∂horizontalZeroWindingMeasure 2) = 2 / 3 := by
  rw [integral_bothWindingHorizontalWeight 2 (by decide)
    (fun x => (twoTorusEastHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusEastHeight v.1
        ∂zeroWindingMeasure 2) *
      (twoTorusDiagonalHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
        ∂zeroWindingMeasure 2))]
  exact twoTorusEastDiagonal_covariance

/-- The north/diagonal covariance through the same actual horizontal-sector
conditioning, retaining the source normalizer and balanced indicator. -/
theorem twoTorusNorthDiagonal_horizontal_covariance :
    (∫ ω : HorizontalZeroWindingEnvironment 2,
      bothWindingHorizontalWeight 2 ω *
        ((twoTorusNorthHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
            ∂zeroWindingMeasure 2) *
         (twoTorusDiagonalHeight ω.1 -
          ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
            ∂zeroWindingMeasure 2))
      ∂horizontalZeroWindingMeasure 2) = 2 / 3 := by
  rw [integral_bothWindingHorizontalWeight 2 (by decide)
    (fun x => (twoTorusNorthHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusNorthHeight v.1
        ∂zeroWindingMeasure 2) *
      (twoTorusDiagonalHeight x -
      ∫ v : ZeroWindingEnvironment 2, twoTorusDiagonalHeight v.1
        ∂zeroWindingMeasure 2))]
  exact twoTorusNorthDiagonal_covariance

end

end SquareIce.TorusLimit
