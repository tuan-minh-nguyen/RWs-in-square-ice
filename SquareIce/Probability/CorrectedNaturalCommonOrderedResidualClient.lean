/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalCommonOrderedResidual
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Concrete ordered two-axis residual client

The diagonal-height environment and zero bounded observable retain the known
nonconstant-walk, nonzero-drift client.  At the ordered nondyadic times `1/3`
and `5/7`, the exact mixed completed/holding residual has the new conditional
expectation identity.  The same client also retains its real-time martingale,
all-time cadlag representative and complete product decomposition, including
fixed occupation and the current/unfinished self/cross correction.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidualClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual

/-- A concrete nontrivial ordered pair for the exact mixed residual.  The
first conjunct rules out a constant-path or zero-drift interpretation. -/
theorem diagonal_mixed_ordered_residual_client
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    Martingale (hermitianCompletedHoldingResidual 0 1
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start)
      completedArrivalRealTimeFiltration
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) |
        completedArrivalRealTimeFiltration (1 / 3 : ℝ≥0)] =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) ∧
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      JumpClock.IsCadlagPath (fun s => hermitianCompletedHoldingResidualReal
        0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s z) ∧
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
  refine ⟨diagonal_zeroCorrector_drift_values C n start,
    martingale_hermitianCompletedHoldingResidual
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start,
    condExp_hermitianCompletedHoldingResidual
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
        (by exact_mod_cast (show (1 / 3 : ℝ) ≤ 5 / 7 by norm_num) :
          (1 / 3 : ℝ≥0) ≤ 5 / 7),
    ae_cadlag_and_realizedHermitianProduct_decomposition
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidualClient
