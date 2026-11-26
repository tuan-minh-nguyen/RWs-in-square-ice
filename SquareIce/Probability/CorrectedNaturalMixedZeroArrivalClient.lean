/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalMixedZeroArrival
import SquareIce.Probability.CorrectedNaturalMixedCurrentCompensationClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Initial off-diagonal mixed-current client

The deterministic diagonal environment and zero-corrector observable retain a
nonzero raw walk. We condition the genuinely off-diagonal axes `0` and `1` on
the no-arrival stratum at time one; neither observable nor residual is set to
zero.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrivalClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival

/-- The complete off-diagonal current/unfinished correction cancels on the
literal zero-arrival stratum for the nonzero raw-walk client. -/
theorem diagonalEnvironment_offDiagonal_zeroArrival_currentCorrection
    (start : Lattice) :
    let Q := (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (1 : ℝ) 0]
    Q[hermitianCurrentResidueCorrection (0 : Axis) (1 : Axis)
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 |
      realTimeStratumPast 0] =ᵐ[Q] 0 := by
  simpa only [NNReal.coe_one] using
    (condExp_hermitianCurrentResidueCorrection_zero
      (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (s := (1 : ℝ≥0)) (by norm_num))

/-- The zero-arrival off-diagonal product equation retains the literal fixed
occupation and the completed-holding residual. -/
theorem diagonalEnvironment_offDiagonal_zeroArrival_productResidual
    (start : Lattice) :
    let Q := (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (1 : ℝ) 0]
    Q[(fun z => realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z (0 : Axis) *
      conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z (1 : Axis)) -
      fixedTimeHermitianOccupation (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z -
      hermitianCompletedHoldingResidual (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start 1 z) |
      realTimeStratumPast 0] =ᵐ[Q] 0 := by
  simpa only [NNReal.coe_one] using
    (condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_zero
      (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (s := (1 : ℝ≥0)) (by norm_num))

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrivalClient
