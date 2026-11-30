import SquareIce.TorusLimit.AdaptiveHighestPathGeometry
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true

/-!
# Concrete nonvacuity of adaptive endpoint avoidance

The radius-eight circuit of `ProtectiveFiniteFibre` is strictly inside the
radius-twelve explored contour. Hence every one of its vertices is a valid
later-path vertex for avoidance of the complete exterior prescription. The
same conclusion restricts to `outerPrescribed`, the actual prescription used
in the finite partial-circuit numerator. This is geometric nonvacuity only,
not a highest-path identification or a probability bound.
-/

open SquareIce Environment.Torus Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.FiniteApplicability

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness

/-- The explicit later-path region is nonempty: `(24,16)` lies on the inner
circuit and therefore strictly inside the explored outer contour. -/
theorem finite_interiorEndpointAvoidanceRegion_nonempty :
    (interiorEndpointAvoidanceRegion outerDomain).Nonempty := by
  apply nonempty_interiorEndpointAvoidanceRegion (z := (24, 16))
  exact innerCircuit_inside_outerDomain (24, 16) (by norm_num [innerCircuit])

/-- Every vertex of the actual radius-eight circuit avoids both endpoints of
every square prescribed by the full exterior observation. -/
theorem innerCircuit_avoids_exteriorObservationSquares :
    AvoidsPrescribedEdgeEndpoints (exteriorObservationSquares outerDomain) innerCircuit := by
  exact avoids_exteriorObservationSquares_of_mem_avoidanceRegion
    (D := outerDomain) (δ := innerCircuit) innerCircuit_inside_outerDomain

/-- The smaller prescription used by the explicit protective fibre is contained
in the canonical full exterior prescription. -/
theorem outerPrescribed_subset_exteriorObservationSquares :
    outerPrescribed ⊆ exteriorObservationSquares outerDomain := by
  intro q hq
  change ¬ (outerDomain.InsideSquare q ∨ outerDomain.CrossingSquare q) at hq
  change ¬ outerDomain.InsideSquare q
  exact fun hi => hq (Or.inl hi)

/-- Consequently the inner circuit is a nonvacuous avoidance witness for the
literal prescription appearing in `finite_partialNegativeCircuit_fibre_mul_le`. -/
theorem innerCircuit_avoids_outerPrescribed :
    AvoidsPrescribedEdgeEndpoints outerPrescribed innerCircuit := by
  exact AvoidsPrescribedEdgeEndpoints.mono
    outerPrescribed_subset_exteriorObservationSquares
    innerCircuit_avoids_exteriorObservationSquares

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.FiniteApplicability
