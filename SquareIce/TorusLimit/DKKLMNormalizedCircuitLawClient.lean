import SquareIce.TorusLimit.DKKLMNormalizedCircuitLaw
import SquareIce.TorusLimit.DKKLMSmallScaleCircuitLawClient

set_option warningAsError true

/-!
# Native period-32 client of the normalized circuit law

This client exercises only the proved bounded-scale branch.  It deliberately
quantifies over the large-scale constant rather than asserting a high-height
estimate.  The probability is the literal unit-weight both-zero conditional
probability on the actual radius-twelve positive contour.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.NormalizedCircuitLaw.Client

open InfiniteVolume GeometricPartialCircuit DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.NormalizedCircuitLaw

/-- On the actual period-32 positive contour, every choice of the (still
unproved) large-scale constant gives the small/large minimum as a lower bound
for the canonical radius-four negative-circuit conditional probability.  No
high-height or planar-family hypothesis occurs in this small-scale consumer. -/
theorem protectiveFiniteFibre_smallLargeCircuitConstant_le (δ : ℝ≥0∞) :
    let p := (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := 32) outerCircuit
    smallLargeCircuitConstant 1 4 δ ≤
      p (Q ∩ negativeCircuitPreimage outerDomain finiteSeed 4 (smallScaleOuter 4)) / p Q := by
  let p := (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
  let Q := positiveBoundaryPreimage (L := 32) outerCircuit
  let U := negativeCircuitPreimage outerDomain finiteSeed 4 (smallScaleOuter 4)
  have hQ : 0 < p Q := by
    dsimp only [p, Q]
    rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent (by decide)
      outerDomain_circuitBoundaryGeometry]
    exact positiveOuterReveal_zeroWinding_pos
  apply (min_le_left _ _).trans
  apply ofReal_le_toOuterMeasure_div_of_measureReal_le
    (zeroWindingPMF 32 1 le_rfl) Q (Q ∩ U) hQ
  dsimp only [Q, U]
  rw [positiveBoundaryPreimage_eq_e8OpenBoundaryEvent (by decide)
    outerDomain_circuitBoundaryGeometry]
  exact protectiveFiniteFibre_smallScaleCircuitConstant_le

/-- The common constant is positive for this client whenever the separate
large-scale input is positive; this positivity does not produce that input. -/
theorem protectiveFiniteFibre_smallLargeCircuitConstant_pos
    {δ : ℝ≥0∞} (hδ : 0 < δ) : 0 < smallLargeCircuitConstant 1 4 δ :=
  smallLargeCircuitConstant_pos (c := (1 : ℝ≥0)) (N := 4) (δ := δ) (by norm_num) hδ

end SquareIce.TorusLimit.DKKLMAuxiliary.NormalizedCircuitLaw.Client
