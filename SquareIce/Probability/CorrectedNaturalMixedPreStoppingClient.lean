/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalMixedPreStopping
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Off-diagonal nonzero-walk client of mixed pre-stopping projection

The deterministic diagonal environment has zero corrector but a genuine
nonconstant unit-step raw walk. The all-count cancellation is instantiated on
the two distinct axes. An explicit first-arrival computation shows that the
raw off-diagonal corrected product itself is not the zero observable.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStoppingClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping

/-- The genuine off-diagonal current/unfinished correction cancels on the
whole positive-time pre-stopping past, not just on one count stratum. -/
theorem diagonalEnvironment_offDiagonal_allCount_preStopping
    (start : Lattice) :
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      hermitianCurrentResidueCorrection (0 : Axis) (1 : Axis)
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 |
      realTimePreStoppingMeasurableSpace 1] =ᵐ[
        independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 := by
  exact condExp_hermitianCurrentResidueCorrection_preStopping
    (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
    exitVisibilityDiagonalEnvironment start (s := (1 : ℝ≥0)) (by norm_num)

/-- Its joint-natural projection at unit time is also zero. -/
theorem diagonalEnvironment_offDiagonal_jointProjection
    (start : Lattice) :
    jointNaturalHermitianCurrentResidueProjection (0 : Axis) (1 : Axis)
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 =ᵐ[
        independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 := by
  exact jointNaturalHermitianCurrentResidueProjection_eq_zero
    (0 : Axis) (1 : Axis) exitVisibilityZeroObservable
    exitVisibilityDiagonalEnvironment start 1

/-- Explicit nonzero raw-walk certificate. At the first arrival with holding
time one half and an east choice, the two raw corrected coordinates are both
one half; in particular their Hermitian product is one quarter. -/
theorem diagonalEnvironment_offDiagonal_rawWalk_product_ne_zero
    (start : Lattice) :
    ∃ z : (ℕ → ℝ) × (ℕ → Choice),
      completedJumpRawProcess (0 : Axis) exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z *
        conj (completedJumpRawProcess (1 : Axis) exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z) ≠ 0 := by
  let T : ℕ → ℝ := fun _ => 1 / 2
  let C : ℕ → Choice := fun _ => (0, true)
  let z : (ℕ → ℝ) × (ℕ → Choice) := (T, C)
  refine ⟨z, ?_⟩
  have h0 : completedJumpRawProcess (0 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start 1 z = 1 / 2 := by
    norm_num [completedJumpRawProcess, rawContinuousDynkinInnovation,
      rateTwoCenteredHolding, rateTwoCenteredValue,
      correctedSkeletonInnovation_zero_eq_initial, initialCorrectedChoiceIncrement,
      z, T, C, exitVisibilityZeroObservable, exitVisibilityDiagonalEnvironment,
      continuousCorrectedDrift, complexEnvironmentGenerator, environmentSeen, drift,
      currentRate, currentForwardRate, currentBackwardRate, InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight, SquareIce.translate,
      spatialJump, latticeCoordinate, InfiniteVolume.step]
  have h1 : completedJumpRawProcess (1 : Axis) exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start 1 z = 1 / 2 := by
    norm_num [completedJumpRawProcess, rawContinuousDynkinInnovation,
      rateTwoCenteredHolding, rateTwoCenteredValue,
      correctedSkeletonInnovation_zero_eq_initial, initialCorrectedChoiceIncrement,
      z, T, C, exitVisibilityZeroObservable, exitVisibilityDiagonalEnvironment,
      continuousCorrectedDrift, complexEnvironmentGenerator, environmentSeen, drift,
      currentRate, currentForwardRate, currentBackwardRate, InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight, SquareIce.translate,
      spatialJump, latticeCoordinate, InfiniteVolume.step]
  rw [h0, h1]
  norm_num

/-- The cancellation and nonzero raw off-diagonal certificate coexist on the
same model, start and coordinate pair. -/
theorem diagonalEnvironment_offDiagonal_projection_and_nonzero_rawWalk
    (start : Lattice) :
    jointNaturalHermitianCurrentResidueProjection (0 : Axis) (1 : Axis)
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1 =ᵐ[
          independentQuenchedLaw exitVisibilityDiagonalEnvironment start] 0 ∧
      ∃ z : (ℕ → ℝ) × (ℕ → Choice),
        completedJumpRawProcess (0 : Axis) exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z *
          conj (completedJumpRawProcess (1 : Axis) exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start 1 z) ≠ 0 := by
  exact ⟨diagonalEnvironment_offDiagonal_jointProjection start,
    diagonalEnvironment_offDiagonal_rawWalk_product_ne_zero start⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStoppingClient
