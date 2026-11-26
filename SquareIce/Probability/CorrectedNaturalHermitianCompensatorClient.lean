/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalHermitianCompensator
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Concrete off-diagonal clients of mixed joint-natural compensation

The diagonal-height environment and zero bounded observable have a nonconstant
raw walk and nonzero drifts `1` and `-1`. The residual projection client is
unconditional. The physical-occupation and normalized-grid clients retain the
mixed joint-natural adaptedness premise explicitly; no reconstruction is
fabricated for this concrete model.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensatorClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal

/-- A fully concrete nonzero-drift client of the joint-natural residual
projection, with ordered nondyadic endpoints. -/
theorem diagonalEnvironment_offDiagonal_residualProjection_client
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    Martingale (jointNaturalHermitianResidualProjection 0 1
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start)
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (5 / 7 : ℝ≥0) |
      jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0)] =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      hermitianCompletedHoldingResidual 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) |
      jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0)] := by
  refine ⟨diagonal_zeroCorrector_drift_values C n start,
    martingale_jointNaturalHermitianResidualProjection 0 1
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start, ?_⟩
  exact condExp_hermitianCompletedHoldingResidual_jointNatural 0 1
    exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    (by exact_mod_cast (show (1 / 3 : ℝ) ≤ 5 / 7 by norm_num) :
      (1 / 3 : ℝ≥0) ≤ 5 / 7)

/-- The same concrete model instantiates the genuine mixed product compensator
as soon as its mixed occupation is supplied as joint-natural adapted. -/
theorem diagonalEnvironment_offDiagonal_occupation_compensator_client
    (start : Lattice) (C : ℕ → Choice) (n : ℕ)
    (hOadapt : StronglyAdapted
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)) :
    (continuousCorrectedDrift 0 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = 1 ∧
      continuousCorrectedDrift 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start C n = -1) ∧
    Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start t z 0 *
        conj (realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start t z 1) -
      fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start t z)
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  exact ⟨diagonal_zeroCorrector_drift_values C n start,
    martingale_hermitianProduct_sub_occupation 0 1 exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start hOadapt⟩

/-- Explicit normalized off-diagonal grid instance at scale two and time step
one. The Doob sum contains one conditional physical-occupation increment. -/
theorem diagonalEnvironment_offDiagonal_normalized_grid_client
    (start : Lattice)
    (hOadapt : StronglyAdapted
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)) :
    normalizedContinuousWindowGridCovariation 2 0 1 exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) 1 =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun z => ∑ k ∈ Finset.range 1, ((2 : ℝ) ^ 2)⁻¹ •
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[fun w =>
          fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start
              (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) (k + 1)) w -
            fixedTimeHermitianOccupation 0 1 exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start
              (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) k) w |
          jointCorrectedNaturalFiltration exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start
            (correctedGridTime (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) k)] z := by
  exact normalizedContinuousWindowGridCovariation_eq_sum_condExp_occupation
    2 0 1 exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    hOadapt (1 / 3 : ℝ≥0) (1 / 5 : ℝ≥0) 1

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensatorClient
