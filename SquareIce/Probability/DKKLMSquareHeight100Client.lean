import SquareIce.Probability.DKKLMSquareCircuitLaw

set_option warningAsError true

/-!
# Positive square-trace conditioning and the height-100 consumer

We transfer the positive flat-square lower bound at height `102` to
height `100` on the square with zero even boundary. The intermediate
circuits constructed from this event are in `DKKLMSquareIntermediateCircuits`.
-/

open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- Every realized square perimeter trace has positive mass under the outer
zero even boundary law, so the conditional denominator is genuinely
positive rather than a formal `0/0` expression. -/
theorem squarePerimeterTrace_probability_pos (a m : ℤ) (hm : 0 ≤ m)
    (H : SignedHom (squareEvenZeroBoundary a m).data) :
    let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    let : Admissible (squareEvenZeroBoundary a m).data :=
      squareEvenZeroBoundary_admissible a m hm
    0 < (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
      (boundaryTraceEvent (squareFaces_subset_squareEvenDomainFaces a m)
        (squareFlatBoundary a m).B H) := by
  let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let : Admissible (squareEvenZeroBoundary a m).data :=
    squareEvenZeroBoundary_admissible a m hm
  exact boundaryTraceEvent_probability_pos _ _ _

/-- If a constant is a lower bound for the actual flat-square circuit
probability at height `102`, the same constant bounds the outer zero even
boundary law's circuit probability at height `100`.  The lower-bound
hypothesis is deliberately not supplied by the geometric development. -/
theorem square_height100_circuit_probability_lower_of_flat_height102
    (a m : ℤ) (hm : 0 ≤ m) (r R c : ℝ)
    (hc : c ≤ flatSquareCircuitProbability a m hm r R 102) :
    let : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    let : Admissible (squareEvenZeroBoundary a m).data :=
      squareEvenZeroBoundary_admissible a m hm
    c ≤ (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
      ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent
        (squareEvenDomainFaces a m) r R 100) := by
  have h := hc.trans (flatSquareCircuitProbability_le_outer a m hm r R 100)
  exact h

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
