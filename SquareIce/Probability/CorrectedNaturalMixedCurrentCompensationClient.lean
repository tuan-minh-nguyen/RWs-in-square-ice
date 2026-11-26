/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalMixedCurrentCompensation
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingaleClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Off-diagonal client of mixed current compensation

The deterministic diagonal/zero-corrector client retains the actual raw walk.
We condition the genuinely off-diagonal axes `0` and `1` on the one-arrival
stratum at time one.  No zero observable or zero holding residual is used.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation

/-- The off-diagonal complete current/unfinished correction cancels on the
literal one-arrival stratum for the nonzero raw-walk client. -/
theorem diagonalEnvironment_offDiagonal_oneArrival_currentCorrection
    (start : Lattice) :
    let Q := (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (1 : ℝ) 1]
    Q[hermitianCurrentResidueCorrection (0 : Axis) (1 : Axis)
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 |
      realTimeStratumPast 1] =ᵐ[Q] 0 := by
  simpa only [Nat.zero_add, NNReal.coe_one] using (condExp_hermitianCurrentResidueCorrection_succ
    (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (s := (1 : ℝ≥0)) (by norm_num) 0)

/-- The same client retains the literal fixed occupation and completed-holding
residual in the equivalent off-diagonal product equation. -/
theorem diagonalEnvironment_offDiagonal_oneArrival_productResidual
    (start : Lattice) :
    let Q := (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (1 : ℝ) 1]
    Q[(fun z => realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z (0 : Axis) *
      conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z (1 : Axis)) -
      fixedTimeHermitianOccupation (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z -
      hermitianCompletedHoldingResidual (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z) |
      realTimeStratumPast 1] =ᵐ[Q] 0 := by
  simpa only [Nat.zero_add, NNReal.coe_one] using
    (condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_succ
      (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (s := (1 : ℝ≥0)) (by norm_num) 0)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensationClient
