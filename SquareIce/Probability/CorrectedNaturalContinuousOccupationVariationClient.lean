import SquareIce.Probability.CorrectedNaturalContinuousOccupationVariation
import SquareIce.Probability.CorrectedNaturalOccupationAdaptationClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Initial-stratum client for continuous occupation finite variation

On the actual zero-arrival good stratum at arbitrary nonnegative time `t`, the
selected version and its exact variation on `[0,t]` are computed using the
initial outgoing physical jump second moment.  The same conclusion includes
the energy-cap bounds for the variation and the occupied increment.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationVariationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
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
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationVariation

/-- A nonzero-time initial-stratum calculation for the selected continuous
version.  No observable or initial physical energy is set to zero. -/
theorem exists_occupationVersion_initialStratum_variation
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (t : ℝ≥0) :
    ∃ Y : ℝ≥0 → QuenchedSpace → ℝ,
      StronglyAdapted (correctedNaturalFiltration i F ω start) Y ∧
      Y t =ᵐ[independentQuenchedLaw ω start]
        fixedTimePhysicalBracketOccupation i F ω start t ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start,
        z ∈ goodRealTimeStratum t 0 →
          Y t z = (t : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start) ∧
          eVariationOn (fun r : ℝ≥0 => Y r z) (Set.univ ∩ Set.Icc 0 t) =
            ENNReal.ofReal ((t : ℝ) *
              (2 * initialPhysicalJumpSecondMoment i F ω start)) ∧
          eVariationOn (fun r : ℝ≥0 => Y r z) (Set.univ ∩ Set.Icc 0 t) ≤
            ENNReal.ofReal (2 * completedJumpEnergyCap i F ω start * (t : ℝ)) ∧
          ‖Y t z‖ ≤ 2 * completedJumpEnergyCap i F ω start * (t : ℝ) := by
  obtain ⟨Y, hY, hversion, _hlim, hreg⟩ :=
    exists_continuous_stronglyAdapted_occupationVersion_regular R
  refine ⟨Y, hY, hversion t, ?_⟩
  filter_upwards [hreg] with z hz hzstratum
  rcases hz with ⟨hzeq, hzero, _hmono, _hlocal, hvar, hvarcap, hnorm⟩
  have hval : Y t z = (t : ℝ) *
      (2 * initialPhysicalJumpSecondMoment i F ω start) := by
    rw [hzeq,
      fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
        i F ω start hzstratum]
    rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [hvar, hzero, sub_zero, hval]
  · simpa using hvarcap (show (0 : ℝ≥0) ≤ t from bot_le)
  · simpa [hzero] using hnorm (show (0 : ℝ≥0) ≤ t from bot_le)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationVariationClient
