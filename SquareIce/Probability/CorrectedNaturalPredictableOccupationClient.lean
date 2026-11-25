import SquareIce.Probability.CorrectedNaturalPredictableOccupation
import SquareIce.Probability.CorrectedNaturalContinuousOccupationClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Clients of the predictable corrected-natural occupation version

The reconstruction premise remains explicit.  The initial-stratum evaluation
retains the actual rate-two outgoing physical energy and is valid on the
proved all-times consistency event, not on an independently selected fixed-time
null-set complement.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation

/-- On a fibre where the selected predictable process is consistent with the
literal occupation at every time, its zero-arrival value is exactly elapsed
time times twice the genuine initial outgoing physical jump energy. -/
theorem predictableOccupationVersion_eq_initialStratum_of_consistent
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    {A : ℝ≥0 → QuenchedSpace → ℝ} {t : ℝ≥0} {z : QuenchedSpace}
    (hconsistent : ∀ s, A s z = fixedTimePhysicalBracketOccupation i F ω start s z)
    (hz : z ∈ goodRealTimeStratum t 0) :
    A t z = (t : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start) := by
  rw [hconsistent t]
  rw [fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
    i F ω start hz]
  rfl

/-- Every predictable version supplied by the principal theorem starts at zero
on its common all-times consistency event. -/
theorem exists_isStronglyPredictable_occupationVersion_ae_time_zero
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i F ω start) A ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
        A t z = fixedTimePhysicalBracketOccupation i F ω start t z) ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start, A 0 z = 0 := by
  obtain ⟨A, hA, hliteral, _hfixedTime⟩ := exists_isStronglyPredictable_occupationVersion R
  refine ⟨A, hA, hliteral, ?_⟩
  filter_upwards [hliteral] with z hz
  rw [hz 0, fixedTimePhysicalBracketOccupation_zero]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupationClient
