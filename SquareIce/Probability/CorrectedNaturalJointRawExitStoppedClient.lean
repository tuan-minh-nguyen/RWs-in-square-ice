/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalJointRawExitStopped
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

/-!
# Concrete two-axis dynamics stopped at a raw exit

The diagonal environment and zero bounded observable from the reviewed exit
client have deterministic drift `(1,-1)` and satisfy the exact reconstruction.
The raw choice paths remain arbitrary unit-step paths. These clients therefore
exercise the new joint stopped martingale, bounded optional sampling and class
DL on a nonconstant-walk model without asserting any nonzero-corrector fact.
-/

open Filter Finset Function MeasurableSpace MeasureTheory Preorder Set TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStoppedClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- In the concrete diagonal model, the possibly-`⊤` raw first exit gives a
martingale of the entire Euclidean corrected vector on its joint natural
filtration. -/
theorem diagonal_zeroCorrector_rawExit_jointStoppedMartingale
    {a : ℝ} (ha : 0 < a) (start : Lattice) :
    Martingale (stoppedProcess
      (realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start) (rawFirstExitRealTime a start))
      (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) :=
  martingale_stoppedProcess_realizedCorrectedVectorProcess_rawExit_jointExit
    ha exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start)

/-- Concrete optional sampling at the raw exit capped by an arbitrary
nonnegative deterministic time. -/
theorem diagonal_zeroCorrector_rawExitCap_optionalSampling
    {a : ℝ} (ha : 0 < a) (start : Lattice) (T : ℝ≥0) :
    let τ := fun z => min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)
    stoppedValue (realizedCorrectedVectorProcess exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start) τ =ᵐ[
        independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
    (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
      realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start T |
      (isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
        ha exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
        exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start)
        T).measurableSpace] :=
  stoppedValue_realizedCorrectedVectorProcess_rawExitCap_ae_eq_condExp_jointExit
    ha exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start) T

/-- Concrete bounded-horizon class DL for the vector stopped at the actual raw
exit. The observation subtype still ranges over all joint-natural times. -/
theorem diagonal_zeroCorrector_rawExit_optionalClassDL
    {a : ℝ} (ha : 0 < a) (start : Lattice) (T : ℝ≥0) :
    UniformIntegrable
      (fun (σ : JointCorrectedNaturalBoundedStoppingTime exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start T) (z : QuenchedSpace) =>
        stoppedValue (stoppedProcess
          (realizedCorrectedVectorProcess exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start)
          (rawFirstExitRealTime a start)) σ.1 z)
      1 (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) :=
  uniformIntegrable_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_rawExit_jointExit
    ha exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start) T

/-- A concrete bounded first-exit fourth-moment budget. Stopping first at the
raw exit and then sampling at its cap is definitionally simplified using the
cap's order with the raw exit; the resulting value is the direct capped value. -/
theorem diagonal_zeroCorrector_rawExitCap_fourthBudget
    {a : ℝ} (ha : 0 < a) (start : Lattice) (T : ℝ≥0) :
    (∫ z, ‖stoppedValue
      (realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start)
      (fun z => min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)) z‖ ^ 4
      ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ≤
        4 * continuousCorrectedFourthMomentBudget exitVisibilityZeroObservable T := by
  let F := exitVisibilityZeroObservable
  let ω := exitVisibilityDiagonalEnvironment
  let V := realizedCorrectedVectorProcess F ω start
  let τ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
    min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)
  let P := independentQuenchedLaw ω start
  have hrecon := diagonal_zeroCorrector_reconstruction start
  have hraw : IsStoppingTime (jointCorrectedNaturalFiltration F ω start)
      (rawFirstExitRealTime a start) :=
    isStoppingTime_rawFirstExitRealTime_jointCorrectedNatural_of_reconstruction
      ha F ω start exitVisibilityDiagonalDrift hrecon
  have hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ :=
    isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
      ha F ω start exitVisibilityDiagonalDrift hrecon T
  have hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0) := fun z => min_le_right _ _
  have hbudget :=
    integral_stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_fourth_le_jointExit
      F ω start hτ hraw hτT
  have hvalue (z : QuenchedSpace) :
      stoppedValue (stoppedProcess V (rawFirstExitRealTime a start)) τ z =
        stoppedValue V τ z := by
    rw [stoppedValue_stoppedProcess_realizedCorrectedVectorProcess_jointExit F ω start hτT]
    congr 2
    funext z
    exact min_eq_left (min_le_left _ _)
  change (∫ z, ‖stoppedValue V τ z‖ ^ 4 ∂P) ≤ _
  calc
    (∫ z, ‖stoppedValue V τ z‖ ^ 4 ∂P) =
        ∫ z, ‖stoppedValue (stoppedProcess V (rawFirstExitRealTime a start)) τ z‖ ^ 4 ∂P := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hvalue]
    _ ≤ _ := hbudget

end

end SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStoppedClient
