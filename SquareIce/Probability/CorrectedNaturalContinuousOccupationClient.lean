import SquareIce.Probability.CorrectedNaturalContinuousOccupation
import SquareIce.Probability.CorrectedNaturalOccupationAdaptationClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Concrete event checks for continuous corrected-natural occupation

The reconstruction premise is displayed explicitly.  The nonzero calculation
concerns the actual zero-arrival stratum and retains the initial outgoing
physical energy; it does not construct that reconstruction for square ice or
assert unconditional predictability/compensation.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationClient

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
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

/-- At the zero-arrival stratum at the half-time dilation, the first
approximant is exactly the elapsed original time times the genuine initial
outgoing physical energy. -/
theorem correctedNaturalOccupationApproximant_zero_initial
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    {t : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum ((1 / 2 : ℝ≥0) * t) 0) :
    correctedNaturalOccupationApproximant R 0 t z =
      (t : ℝ) * initialPhysicalJumpSecondMoment i F ω start := by
  have hdilation : occupationTimeDilation 0 = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq
    rw [occupationTimeDilation_coe]
    norm_num
  change correctedNaturalOccupationVersionProcess R (occupationTimeDilation 0 * t) z = _
  rw [hdilation]
  change correctedNaturalOccupationVersion (R ((1 / 2 : ℝ≥0) * t)) z = _
  rw [correctedNaturalOccupationVersion_eq_occupation_of_mem_goodStratum (R _) hz]
  rw [fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
    i F ω start hz]
  unfold initialStratumPhysicalOccupation
  simp only [NNReal.coe_mul]
  norm_num
  ring

/-- The common good-clock event also makes every time-zero approximant exactly
zero; no separately chosen sequence of null events is used. -/
theorem ae_correctedNaturalOccupationApproximant_time_zero
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ n,
      correctedNaturalOccupationApproximant R n 0 z = 0 := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
  intro n
  rw [correctedNaturalOccupationApproximant_eq_of_good R hz]
  simp [fixedTimePhysicalBracketOccupation_zero]

/-- The selected continuous version starts at zero almost surely. -/
theorem exists_occupationVersion_ae_time_zero
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ Y : ℝ≥0 → QuenchedSpace → ℝ,
      StronglyAdapted (correctedNaturalFiltration i F ω start) Y ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        Continuous (fun t => Y t z)) ∧ ∀ᵐ z ∂independentQuenchedLaw ω start, Y 0 z = 0 := by
  obtain ⟨Y, hY, _hversion, hlim, hind⟩ :=
    exists_continuous_stronglyAdapted_occupationVersion R
  refine ⟨Y, hY, ?_, ?_⟩
  · filter_upwards [hlim] with z hz
    exact hz.1
  · filter_upwards [hind] with z hz
    rw [hz, fixedTimePhysicalBracketOccupation_zero]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationClient
