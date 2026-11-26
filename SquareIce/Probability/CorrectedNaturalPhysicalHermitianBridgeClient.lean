/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalPhysicalHermitianBridge
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Concrete off-diagonal physical Hermitian client

The diagonal-height environment and zero bounded observable give a genuinely
nonconstant raw walk and deterministic drifts `1` and `-1`.  The two axes and
nondyadic positive endpoints make the same-block off-diagonal instance
nontrivial without claiming any physical small-mass or corrector statistics.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridgeClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.JointNormalizedCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge

/-- A real off-diagonal, all-count joint-natural client at time `1/3`. -/
theorem diagonal_zeroCorrector_offDiagonal_jointNatural_client
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      (fun z => realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z 0 *
        conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z 1) -
        fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z -
        hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z) |
      jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0)] =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 := by
  refine ⟨diagonal_zeroCorrector_drift_values C n start, ?_⟩
  exact condExp_realizedHermitianProduct_sub_occupation_sub_completedResidual_jointNatural
    0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (1 / 3 : ℝ≥0)

/-- The literal normalized off-diagonal covariance on the block from `1/3` to
`5/7`, at nonzero spatial scale `2`. -/
theorem diagonal_zeroCorrector_offDiagonal_sameBlock_client
    (start : Lattice) :
    normalizedRealizedCorrectedIncrementCovariance 2 0 1
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
        (1 / 3 : ℝ≥0) (5 / 7 : ℝ≥0) =
      ((2 : ℝ) : ℂ)⁻¹ ^ 2 *
        (((∫ z, fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) z
              ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) +
            ∫ z, hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) z
              ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) -
          ((∫ z, fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z
              ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) +
            ∫ z, hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) z
              ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start)) := by
  exact normalizedRealizedCorrectedIncrementCovariance_eq_occupation_add_completedResidual_sub
    2 0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
      (by norm_num : (0 : ℝ≥0) < 1 / 3)
      (by exact_mod_cast (show (1 / 3 : ℝ) ≤ 5 / 7 by norm_num) :
        (1 / 3 : ℝ≥0) ≤ 5 / 7)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridgeClient
