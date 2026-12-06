import SquareIce.Probability.ExternalFiniteCoordinateClopen
import SquareIce.Probability.RaySpinkaLimitCoupling

/-!
# Client: weak limits of arbitrary finite-coordinate box bounds

This is a client of the adapted topology lemma and the existing SquareIce
weak-limit mechanism.  The event is an arbitrary finite-coordinate box, not
`Set.univ`, a zero-probability event, or a new probabilistic hypothesis.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped Topology

namespace SquareIce.ExternalFiniteCoordinateClopen

set_option warningAsError true

/-- An eventual real-mass bound for a fixed finite-coordinate box passes to
the weak limit of probability measures on the same product configuration
carrier. -/
theorem measureReal_finiteCoordinateBox_le_of_tendsto_probabilityMeasure
    {ι : Type*} {Ξ : ι → Type*}
    [∀ i, TopologicalSpace (Ξ i)] [∀ i, DiscreteTopology (Ξ i)]
    [MeasurableSpace (∀ i, Ξ i)] [OpensMeasurableSpace (∀ i, Ξ i)]
    {Q : ℕ → ProbabilityMeasure (∀ i, Ξ i)} {π : ProbabilityMeasure (∀ i, Ξ i)}
    (hQ : Tendsto Q atTop (𝓝 π))
    (s : Finset ι) (t : ∀ i, Set (Ξ i)) (r : ℝ)
    (hbound : ∀ᶠ n in atTop,
      (Q n : Measure (∀ i, Ξ i)).real ((s : Set ι).pi t) ≤ r) :
    (π : Measure (∀ i, Ξ i)).real ((s : Set ι).pi t) ≤ r := by
  exact RaySpinka.LimitCoupling.measureReal_le_of_tendsto_probabilityMeasure hQ
    (ProbabilityTheory.isClopen_finset_pi_of_discrete s t) r hbound

end SquareIce.ExternalFiniteCoordinateClopen
