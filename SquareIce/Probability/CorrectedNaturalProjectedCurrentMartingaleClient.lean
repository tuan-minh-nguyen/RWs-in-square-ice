/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingale
import SquareIce.Probability.CorrectedNaturalFittedCompensatedSquareClient

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Nonzero occupation client of the projected-correction cancellation

The diagonal zero-corrector model has nonzero physical jump energy.  The full
projected current/unfinished correction is zero while the literal occupation
before the first unit-time arrival is one.  Thus the new cancellation is not
established by choosing the zero observable or deleting the raw walk.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingaleClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquareClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale

/-- Nonzero diagonal client: the complete projection vanishes at time one,
while literal physical occupation on the initial no-arrival stratum is one. -/
theorem diagonal_projectedCorrection_zero_and_occupation_initialStratum_one
    (i : Axis) (start : Lattice) :
    jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        z ∈ goodRealTimeStratum 1 0 →
          fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z = 1 := by
  refine ⟨jointNaturalCurrentResidueProjection_eq_zero
    i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1, ?_⟩
  filter_upwards with z hz
  rw [fixedTimePhysicalBracketOccupation_eq_initialStratum_of_mem_goodStratum_zero
    i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start hz,
    initialStratumPhysicalOccupation, diagonal_initialPhysicalJumpSecondMoment]
  norm_num

/-- Under the native reconstruction/null-visibility inputs, the literal unit
initial diagonal increment has zero conditional mean after subtracting the
nonzero physical occupation increment. -/
theorem diagonal_unit_conditionalIncrement_sub_occupation_eq_zero
    {i : Axis} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start A = 0 →
        MeasurableSet[correctedNaturalFiltration i
          exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s] A) :
    let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
    let N := jointCorrectedNaturalFiltration exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start
    let D := realizedCorrectedVectorIncrement exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start
    P[fun z => Complex.normSq (D 0 1 z i) -
      (fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z -
        fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 0 z) | N 0] =ᵐ[P] 0 := by
  exact condExp_normSq_increment_sub_occupationVersion_eq_zero
    i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    (fixedTimePhysicalBracketOccupation i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start)
    (stronglyAdapted_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull)
    (fun _u => Filter.EventuallyEq.rfl) (show (0 : ℝ≥0) ≤ 1 by norm_num)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingaleClient
