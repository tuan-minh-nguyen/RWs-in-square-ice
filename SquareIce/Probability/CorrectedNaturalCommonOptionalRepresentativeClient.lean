/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalCommonOptionalRepresentative
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Concrete two-axis client of the common optional mixed representative

The diagonal-height environment and zero bounded observable give a genuine
nonconstant-walk, nonzero-drift instance.  This client instantiates both axes
at the nondyadic time `1/3`, checks adaptedness, integrability and zero stopped
holding mean, and obtains one common event for all-time cadlag regularity and
the complete mixed product decomposition.  It does not assert a nonzero
corrector or a nonzero mixed covariation.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentativeClient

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

/-- A concrete nondyadic two-axis application.  The first conjunct records the
nonzero drift, so the client is not a constant-path or zero-drift example. -/
theorem diagonal_mixed_common_optional_client
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    StronglyAdapted completedArrivalRealTimeFiltration
      (hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start) ∧
    Integrable (hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0))
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    (∫ z, stoppedValue (hermitianHoldingDefectProcess 0 1
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start)
        (firstArrivalAfter ((1 / 3 : ℝ≥0) : ℝ)) z
      ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) = 0 ∧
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
    stronglyAdapted_hermitianCompletedHoldingResidual
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start,
    integrable_hermitianCompletedHoldingResidual
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
        (1 / 3 : ℝ≥0),
    integral_hermitianHoldingDefectProcess_firstArrivalAfter
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
        (1 / 3 : ℝ≥0),
    ae_cadlag_and_realizedHermitianProduct_decomposition
      0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentativeClient
