import SquareIce.Probability.CorrectedNaturalOccupationAdaptation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Native clients for corrected-natural occupation reconstruction

These clients keep the zero-arrival and time-zero cases explicit.  The first
nonzero-time calculation contains the actual initial outgoing physical energy;
it is not a zero or constant-observable simplification.  The second client
shows that the reconstructed version returns that same value on the literal
zero-arrival good stratum.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

/-- Exact literal occupation before the first arrival on a good clock fibre.
The factor `s` is the initial age and the outgoing initial physical energy is
retained with its rate-two factor. -/
theorem fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 0) :
    fixedTimePhysicalBracketOccupation i F ω start s z =
      initialStratumPhysicalOccupation i F ω start s := by
  rw [fixedTimePhysicalBracketOccupation_eq_strictPrefix_of_mem_goodStratum
    i F ω start hz]
  exact strictPrefixPhysicalOccupation_zero i F ω start s z

/-- The reconstructed corrected-natural version returns the literal nonzero-
time initial-stratum value; no null-completion premise is needed for this
pointwise good-stratum calculation. -/
theorem correctedNaturalOccupationVersion_eq_initialStratum_of_mem_goodStratum_zero
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {s : ℝ≥0} (R : CorrectedNaturalPrefixReconstruction i F ω start s)
    {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s 0) :
    correctedNaturalOccupationVersion R z = initialStratumPhysicalOccupation i F ω start s := by
  rw [correctedNaturalOccupationVersion_eq_occupation_of_mem_goodStratum R hz]
  exact fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
    i F ω start hz

/-- At deterministic time zero the literal occupation is an actually constant
zero function, hence strongly measurable on the unmodified natural past. -/
theorem stronglyMeasurable_fixedTimePhysicalBracketOccupation_time_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyMeasurable[correctedNaturalFiltration i F ω start 0]
      (fixedTimePhysicalBracketOccupation i F ω start 0) := by
  have hzero : fixedTimePhysicalBracketOccupation i F ω start 0 =
      (fun _ : QuenchedSpace => (0 : ℝ)) := by
    funext z
    exact fixedTimePhysicalBracketOccupation_zero i F ω start z
  rw [hzero]
  exact stronglyMeasurable_const

end

end SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
