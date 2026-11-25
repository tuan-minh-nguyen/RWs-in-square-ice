import SquareIce.Probability.CorrectedNaturalContinuousOccupation

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Finite variation of the continuous corrected-natural occupation version

The selected continuous corrected-natural version is identified with the
literal physical occupation at all times on one common almost-everywhere
event.  On that same event we transfer initial vanishing, monotonicity, local
bounded variation, the exact interval variation, and the physical energy-cap
increment bounds.  The selection's fixed-time version and uniform-approximant
clauses are retained explicitly.

This is path regularity of the conditional occupation version only.  It does
not construct the prefix reconstruction, prove strong predictability, or
supply a product compensator, covariation limit, tightness, or either main
square-ice target.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationVariation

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
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

/-- The Wave-87 continuous strongly adapted occupation version has, on one
common AE event, all the exact monotone finite-variation structure of the
literal physical occupation.  Every compact time interval is included; the
uniform approximation on every horizon and all fixed-time versions remain
part of the conclusion. -/
theorem exists_continuous_stronglyAdapted_occupationVersion_regular
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ Y : ℝ≥0 → QuenchedSpace → ℝ,
      StronglyAdapted (correctedNaturalFiltration i F ω start) Y ∧
      (∀ t, Y t =ᵐ[independentQuenchedLaw ω start]
        fixedTimePhysicalBracketOccupation i F ω start t) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        Continuous (fun t => Y t z) ∧ ∀ T : ℝ≥0,
          TendstoUniformlyOn (fun n t => correctedNaturalOccupationApproximant R n t z)
            (fun t => Y t z) atTop (Set.Iic T)) ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start,
        (∀ t, Y t z = fixedTimePhysicalBracketOccupation i F ω start t z) ∧
        Y 0 z = 0 ∧
        Monotone (fun t => Y t z) ∧
        LocallyBoundedVariationOn (fun t => Y t z) Set.univ ∧
        (∀ s t : ℝ≥0,
          eVariationOn (fun r : ℝ≥0 => Y r z) (Set.univ ∩ Set.Icc s t) =
            ENNReal.ofReal (Y t z - Y s z)) ∧
        (∀ {s t : ℝ≥0}, s ≤ t →
          eVariationOn (fun r : ℝ≥0 => Y r z) (Set.univ ∩ Set.Icc s t) ≤
            ENNReal.ofReal (2 * completedJumpEnergyCap i F ω start *
              ((t : ℝ) - (s : ℝ)))) ∧
        ∀ {s t : ℝ≥0}, s ≤ t →
          ‖Y t z - Y s z‖ ≤ 2 * completedJumpEnergyCap i F ω start *
            ((t : ℝ) - (s : ℝ)) := by
  obtain ⟨Y, hY, hversion, hlim, hind⟩ :=
    exists_continuous_stronglyAdapted_occupationVersion R
  refine ⟨Y, hY, hversion, hlim, ?_⟩
  filter_upwards [hlim, hind] with z hzlim hzeq
  have hfun : (fun t => Y t z) =
      (fun t => fixedTimePhysicalBracketOccupation i F ω start t z) := by
    funext t
    exact hzeq t
  refine ⟨hzeq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hzeq, fixedTimePhysicalBracketOccupation_zero]
  · rw [hfun]
    exact monotone_fixedTimePhysicalBracketOccupation i F ω start z
  · rw [hfun]
    exact locallyBoundedVariationOn_fixedTimePhysicalBracketOccupation i F ω start z
  · intro s t
    rw [hfun]
    simpa only [hzeq] using
      eVariationOn_fixedTimePhysicalBracketOccupation i F ω start s t z
  · intro s t hst
    rw [hfun]
    exact eVariationOn_fixedTimePhysicalBracketOccupation_le i F ω start hst z
  · intro s t hst
    simpa only [hzeq] using
      norm_fixedTimePhysicalBracketOccupation_sub_le i F ω start hst z

end

end SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupationVariation
