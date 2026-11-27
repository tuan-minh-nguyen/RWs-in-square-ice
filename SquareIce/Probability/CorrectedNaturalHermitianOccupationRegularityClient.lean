/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalHermitianOccupationRegularity
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingaleClient
import SquareIce.Probability.CorrectedNaturalCommonOrderedResidual

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Nonzero clients of mixed-occupation regularity

The first client is unconditional: on the native diagonal zero-corrector model,
the diagonal mixed occupation before the first unit-time arrival is the
nonzero complex number one on the common identification event.  The second
client keeps the arbitrary-axis joint-natural adaptedness hypothesis visible,
adds literal strong predictability from the new path theorem, and retains the
actual mixed product compensator and current/unfinished decomposition.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularityClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingaleClient
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity

/-- The diagonal Hermitian occupation is genuinely nonzero on the native
zero-corrector/nonconstant-walk client.  No reconstruction or adaptedness
premise is used. -/
theorem diagonal_mixedOccupation_initialStratum_one
    (i : Axis) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      z ∈ goodRealTimeStratum 1 0 →
        fixedTimeHermitianOccupation i i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z = 1 := by
  filter_upwards [
    ae_fixedTimeHermitianOccupation_self_eq_ofReal i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start,
    (diagonal_projectedCorrection_zero_and_occupation_initialStratum_one
      i start).2] with z hherm hphysical hz
  rw [hherm 1, hphysical hz]
  norm_num

/-- For arbitrary distinct axes, adaptedness alone now yields a strongly
predictable literal occupation and an every-path continuous path.  The mixed
product-minus-occupation martingale is the same one proved by the compensator;
no current or holding residue is discarded. -/
theorem diagonal_offDiagonal_predictable_and_compensator_of_adapted
    (start : Lattice)
    (hOadapt : StronglyAdapted
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)) :
    IsStronglyPredictable
        (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start)
        (fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start) ∧
      (∀ z, Continuous (fun s : ℝ≥0 =>
        fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start s z)) ∧
      Martingale (fun (t : ℝ≥0) z =>
        realizedCorrectedVectorProcess exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start t z 0 *
          conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start t z 1) -
        fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start t z)
        (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        ∀ s : ℝ≥0,
          realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start s z 0 *
            conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start s z 1) =
          fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start s z +
            hermitianCurrentResidueCorrection 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start s z +
            hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start s z := by
  refine ⟨isStronglyPredictable_fixedTimeHermitianOccupation_of_adapted
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start hOadapt,
    fun z => continuous_fixedTimeHermitianOccupation
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start z,
    martingale_hermitianProduct_sub_occupation
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start hOadapt,
    ?_⟩
  filter_upwards [ae_cadlag_and_realizedHermitianProduct_decomposition
    0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start]
    with z hz
  exact hz.2

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularityClient
