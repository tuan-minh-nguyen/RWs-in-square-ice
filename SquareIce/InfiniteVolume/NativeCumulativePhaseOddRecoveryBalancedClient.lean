/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseOddRecovery
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourierBalancedClient

/-!
# Canonical balanced-plane client of direct phase-zero recovery

The direct phase-zero physical amplitudes use the original unphased increments
but do not require the unavailable scalar face-agreement promoter. Their common
cutoff budgets have exact factors two (`N2`, squared) and four (`N4`, squared)
relative to the augmented phase budgets. All geometric inputs remain explicit.
These are direct increment bounds, not a covariance promotion, a legacy
`celmass2` identity, a changing-cell response or a QIP statement.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.BalancedClient

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery

noncomputable section

/-- At every cutoff the direct unphased amplitudes on the canonical balanced
plane are controlled by the actual augmented coefficients. -/
theorem balancedPlane_phaseZeroDirect_coefficients_le_phase
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) (Q : Datum2) :
    phaseZeroDirectN2xi P.model
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N) Q ≤
      Real.sqrt 2 * phaseCelmass2N2xi P.model E hradius (by linarith : 10 < E.beta) N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N) Q ∧
    phaseZeroDirectN4 P.model
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N) ≤
      2 * phaseCelmass2N4 P.model E hradius hβ N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N) := by
  exact ⟨phaseZeroDirectN2xi_le_sqrt_two_phase P.model E hradius
      (by linarith : 10 < E.beta) N _ (balancedPlaneNativePhaseDictionary P E hradius N) Q,
    phaseZeroDirectN4_le_two_phase P.model E hradius hβ N _
      (balancedPlaneNativePhaseDictionary P E hradius N)⟩

/-- Common-cutoff direct physical-amplitude budgets. The constants are exactly
`2 * (160F)` and `4 * phaseNativeFourthBudgetConstant`, not asserted bounds on
the old covariance-dependent scalar coefficients. -/
theorem balancedPlane_phaseZeroDirect_hN2_hN4_explicit_constants
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    {ν r s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    let F := cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) (leastNativeCommonDyadicCutoff hβ r s)
    (4 * (r * s * phaseZeroDirectN2xi P.model F
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (2 * (160 * dyadicIncrementSecondFactor E.beta)) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseZeroDirectN4 P.model F) ^ 2 ≤
      (4 * phaseNativeFourthBudgetConstant ν E.beta) * (s * d + s⁻¹)) := by
  dsimp only
  obtain ⟨h2, h4⟩ := phaseCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    P.model E hradius hβ _ (balancedPlaneNativePhaseDictionary P E hradius _)
    p hp hν hr hs hd
  constructor
  · calc
      _ ≤ 2 * ((160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) :=
        phaseZeroDirect_hN2_of_phase_hN2 P.model E hradius
          (by linarith : 10 < E.beta) _ _ (balancedPlaneNativePhaseDictionary P E hradius _)
          (FiniteCell.pair p (s • p)) h2
      _ = _ := by ring
  · calc
      _ ≤ 4 * (phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) :=
        phaseZeroDirect_hN4_of_phase_hN4 P.model E hradius hβ _ _
          (balancedPlaneNativePhaseDictionary P E hradius _) hν h4
      _ = _ := by ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.BalancedClient

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.BalancedClient.balancedPlane_phaseZeroDirect_coefficients_le_phase
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.PhaseOddRecovery.BalancedClient.balancedPlane_phaseZeroDirect_hN2_hN4_explicit_constants
