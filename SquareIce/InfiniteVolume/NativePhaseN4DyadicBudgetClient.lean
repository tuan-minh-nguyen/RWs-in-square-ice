/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseN4DyadicBudget
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionaryClient
import SquareIce.InfiniteVolume.NativeN4DyadicBudgetClient

/-!
# Real-object and numerical clients of the phase `N4` budget

The balanced-plane statements use the actual native cumulative phase field and
canonical three-path dictionary, with all crossing-arm/radius inputs retained.
The numerical checks distinguish a genuinely nonzero estimate from the zero
amplitude degeneration and evaluate the sharp zero-band normalization exactly.
The final actual-orbit witness concerns the existing scalar native increment;
it is not claimed to be a nonzero phase-tail or physical-response witness.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.FiniteOrbitExample

noncomputable section

/-- The actual balanced-plane cumulative field has the exact three-native-tail
representation and the conservative two-origin `L⁴` bound. -/
theorem balancedPlane_phaseCelmass2N4_eq_native_and_le
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (N : ℕ) :
    (phaseCelmass2N4 P.model E hradius hβ N
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N)
      (balancedPlaneNativePhaseDictionary P E hradius N) =
      ‖nativePhaseComplexTail4 P.model E hradius N (-step 1)‖ +
      ‖nativePhaseComplexTail4 P.model E hradius N (-step 0)‖ +
      ‖nativePhaseComplexTail4 P.model E hradius N (-(step 0 + step 1))‖) ∧
    phaseCelmass2N4 P.model E hradius hβ N
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius) N)
      (balancedPlaneNativePhaseDictionary P E hradius N) ≤
      3 * (2 * nativeShiftedTailBound4 E.beta N) := by
  exact ⟨phaseCelmass2N4_eq_native _ _ _ _ _ _ _,
    phaseCelmass2N4_le_three_two_nativeShiftedTailBound4 _ _ _ _ _ _ _⟩

/-- Both augmented stream budgets for the actual balanced-plane native field
at the same deterministic cutoff and canonical phase dictionary. -/
theorem balancedPlane_phaseCelmass2_hN2_hN4
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    {ν r s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    let N := leastNativeCommonDyadicCutoff hβ r s
    let F := cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) N
    let C := balancedPlaneNativePhaseDictionary P E hradius N
    (4 * (r * s * phaseCelmass2N2xi P.model E hradius (by linarith : 10 < E.beta)
      N F C (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseCelmass2N4 P.model E hradius hβ N F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  dsimp only
  exact phaseCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    P.model E hradius hβ _ _ p hp hν hr hs hd

/-- At `r=s=2`, `R=16`, `K=4`, the doubled-tail left side is exactly `9216`,
four times the existing scalar value `2304`. -/
theorem numeric_phaseFourth_amplitude_value :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (2 * (4 / (16 : ℝ))))) ^ 2 = 9216 := by
  norm_num

/-- Nonzero generic client with `K=4`, `R=16`, and the exact phase budget
constant `B4=9216*4^2=147456`. -/
theorem numeric_phaseFourth_amplitude_sq_le :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (2 * (4 / (16 : ℝ))))) ^ 2 ≤
      147456 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply phaseFourth_amplitude_sq_le_of_dyadic_scale
    (ν := 1) (r := 2) (s := 2) (d := 0) (R := 16) (K := 4) (B4 := 147456)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Degenerate normalization: zero native amplitude gives exactly zero before
and after doubling. No positive lower bound is invented. -/
theorem numeric_phaseFourth_amplitude_zero_value :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (2 * (0 / (16 : ℝ))))) ^ 2 = 0 := by
  norm_num

/-- The zero-amplitude client is compatible with the zero budget constant. -/
theorem numeric_phaseFourth_amplitude_zero_budget :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (2 * (0 / (16 : ℝ))))) ^ 2 ≤
      0 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply phaseFourth_amplitude_sq_le_of_dyadic_scale
    (ν := 1) (r := 2) (s := 2) (d := 0) (R := 16) (K := 0) (B4 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Actual native-tail geometric client at exponent twenty-six and band four. -/
theorem numeric_phaseFourth_hbudget_twentySix_four :
    (256 / (1 : ℝ)) *
      (2 * 2 * (3 * (2 * nativeShiftedTailBound4 26 4))) ^ 2 ≤
      phaseNativeFourthBudgetConstant 1 26 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply phaseFourth_hbudget_of_rate_scale
    (β := 26) (ν := 1) (r := 2) (s := 2) (d := 0)
    (B4 := phaseNativeFourthBudgetConstant 1 26)
    (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num) (by norm_num)
    _ le_rfl
  rw [dyadicIncrementFourthRate_twentySix]
  norm_num

/-- The endpoint phase budget normalization is genuinely nonzero. -/
theorem phaseNativeFourthBudgetConstant_one_twentySix_ne_zero :
    phaseNativeFourthBudgetConstant 1 26 ≠ 0 :=
  ne_of_gt (phaseNativeFourthBudgetConstant_pos (by norm_num) (by norm_num))

/-- Existing actual square-ice non-vacuity beside the new nonzero constant.
This does not construct the crossing-arm interface or a nonzero phase tail. -/
theorem actual_native_increment_and_nonzero_phase_budget :
    complexifyLp4 (normalizedIncrementLp4 actualBand seed) ≠ 0 ∧
      phaseNativeFourthBudgetConstant 1 26 ≠ 0 := by
  exact ⟨NativeCelmass2N4.Client.complexified_nativeIncrementLp4_ne_zero,
    phaseNativeFourthBudgetConstant_one_twentySix_ne_zero⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget.Client
