/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.DiagonalArrowDeterministicCovariation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Nonvacuous deterministic-covariation client

The observable is the nonconstant local east arrow, not the zero corrector.
A positive-probability initial stratum retains nonzero diagonal occupation and
zero cross occupation.  The same model defeats the old all-time one-axis
prefix-reconstruction premise, so the new deterministic common covariation is
not obtained by supplying that false premise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariationClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensatorClient
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptationClient
open SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariation

/-- A genuine nonzero finite-time client of the common covariation. -/
theorem diagonalArrow_nonzero_occupation_and_reconstruction_obstruction
    (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (goodRealTimeStratum 1 0) ≠ 0 ∧
      diagonalArrowObservable.toFun exitVisibilityDiagonalEnvironment ≠
        diagonalArrowObservable.toFun
          (SquareIce.reverse exitVisibilityDiagonalEnvironment) ∧
      (∀ z ∈ goodRealTimeStratum 1 0,
        fixedTimeHermitianOccupation 0 0 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 z = 1) ∧
      (∀ z ∈ goodRealTimeStratum 1 0,
        fixedTimeHermitianOccupation 0 1 diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start 1 z = 0) ∧
      ((∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction 0 diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s) → False) := by
  refine ⟨diagonal_goodInitialStratum_ne_zero start,
    diagonalArrowObservable_nonconstant, ?_, ?_,
    diagonalArrow_allTime_reconstruction_unavailable start⟩
  · intro z hz
    rw [fixedTimeHermitianOccupation_eq_linear_of_mem_goodZeroStratum
      0 0 start hz]
    exact diagonalArrowLinearCovariation_self 0 start 1 |>.trans (by norm_num)
  · intro z hz
    rw [fixedTimeHermitianOccupation_eq_linear_of_mem_goodZeroStratum
      0 1 start hz]
    exact diagonalArrowLinearCovariation_offDiagonal start 1

/-- Every premise of the common regular covariation package is discharged on
this client, and its normalized diagonal and off-diagonal limits are exact. -/
theorem diagonalArrow_regular_and_normalized_client (start : Lattice) :
    (∀ i j : Axis,
      IsStronglyPredictable (jointCorrectedNaturalFiltration diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start)
        (fun s _ => diagonalArrowLinearCovariation i j start s) ∧
      (∀ s, Integrable (fun _ : QuenchedSpace =>
        diagonalArrowLinearCovariation i j start s)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)) ∧
      (∀ _z : QuenchedSpace, Continuous (fun s : ℝ≥0 =>
        diagonalArrowLinearCovariation i j start s)) ∧
      (∀ _z : QuenchedSpace, LocallyBoundedVariationOn (fun s : ℝ≥0 =>
        diagonalArrowLinearCovariation i j start s) Set.univ) ∧
      (∀ _z : QuenchedSpace, diagonalArrowLinearCovariation i j start 0 = 0) ∧
      (∀ s, jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s =ᵐ[
          independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        fun _ => diagonalArrowLinearCovariation i j start s) ∧
      Martingale (fun (s : ℝ≥0) z =>
        realizedCorrectedVectorProcess diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start s z i *
          conj (realizedCorrectedVectorProcess diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start s z j) -
          diagonalArrowLinearCovariation i j start s)
        (jointCorrectedNaturalFiltration diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)) ∧
    (∀ i : Axis, ∀ s : ℝ≥0, Tendsto (fun T : ℝ≥0 =>
      ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
        diagonalArrowLinearCovariation i i start (T * s)) atTop (nhds (s : ℝ))) ∧
    (∀ s : ℝ≥0, Tendsto (fun T : ℝ≥0 =>
      ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
        diagonalArrowLinearCovariation 0 1 start (T * s)) atTop (nhds 0)) := by
  exact ⟨diagonalArrow_regularCommonCovariation_package start,
    fun i s => tendsto_normalized_diagonalArrowLinearCovariation_self i start s,
    tendsto_normalized_diagonalArrowLinearCovariation_offDiagonal start⟩

end

end SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariationClient
