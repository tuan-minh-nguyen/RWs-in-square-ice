/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourier
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionaryClient

/-!
# Intended-schedule client of the scalar phase-mean dictionary

On a supplied `BalancedPlaneLimit`, the actual cumulative field and canonical
three-path dictionary instantiate the phase-mean coefficient bounds at every
cutoff.  The common-cutoff constants are `160F` and `(9216/ν)K²`.  The radius
and crossing-arm inputs remain explicit, and these are coefficients of the new
phase-mean cutoff, not the old unphased scalar coefficient and not a response.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.BalancedClient

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- At every cutoff the literal native phase-mean coefficients are dominated
by the actual augmented coefficients, with constant one. -/
theorem balancedPlane_phaseMean_coefficients_le_phase
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) (Q : Datum2) :
    boundedCelmass2N2xi P.model
        (phaseMeanField (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)) Q ≤
      phaseCelmass2N2xi P.model E hradius (by linarith : 10 < E.beta) N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N) Q ∧
    boundedCelmass2N4 P.model
        (phaseMeanField (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)) ≤
      phaseCelmass2N4 P.model E hradius hβ N
        (cumulativeNormalizedPhaseField P.model
          (actualOddFiniteField P.model E hradius) N)
        (balancedPlaneNativePhaseDictionary P E hradius N) := by
  exact ⟨boundedPhaseMeanCelmass2N2xi_le_phase P.model E hradius
      (by linarith : 10 < E.beta) N _ (balancedPlaneNativePhaseDictionary P E hradius N) Q,
    boundedPhaseMeanCelmass2N4_le_phase P.model E hradius hβ N _
      (balancedPlaneNativePhaseDictionary P E hradius N)⟩

/-- The same constants as the native augmented common-cutoff budget, now for
actual scalar phase-mean coefficients on the intended cutoff schedule. -/
theorem balancedPlane_phaseMean_hN2_hN4_explicit_constants
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    {ν r s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    let F := cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) (leastNativeCommonDyadicCutoff hβ r s)
    (4 * (r * s * boundedCelmass2N2xi P.model (phaseMeanField F)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * boundedCelmass2N4 P.model (phaseMeanField F)) ^ 2 ≤
      ((9216 / ν) * (nativeFourthDyadicAmplitude E.beta) ^ 2) *
        (s * d + s⁻¹)) := by
  dsimp only
  obtain ⟨h2, h4⟩ := phaseMean_hN2_hN4_of_leastNativeCommonDyadicCutoff
    P.model E hradius hβ _ (balancedPlaneNativePhaseDictionary P E hradius _)
    p hp hν hr hs hd
  constructor
  · exact h2
  · calc
      _ ≤ phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹) := h4
      _ = ((9216 / ν) * (nativeFourthDyadicAmplitude E.beta) ^ 2) *
          (s * d + s⁻¹) := by
        unfold phaseNativeFourthBudgetConstant
        ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.BalancedClient

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.BalancedClient.balancedPlane_phaseMean_coefficients_le_phase
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.BalancedClient.balancedPlane_phaseMean_hN2_hN4_explicit_constants
