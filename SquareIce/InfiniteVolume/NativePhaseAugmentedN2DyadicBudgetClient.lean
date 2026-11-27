/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseAugmentedN2DyadicBudget
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridgeClient
import SquareIce.InfiniteVolume.NativePhaseN4DyadicBudgetClient
import SquareIce.InfiniteVolume.NativeN2DyadicBudgetClient

/-!
# Balanced-plane clients of the joint-carrier native stream budgets

The field is the actual native cumulative normalized phase field on a supplied
`BalancedPlaneLimit`. The three `N2` observables use its joint product law and
canonical dictionary. No finite test cell supplies plane statistics, and no
`celiso`, physical-response, QIP, or nonzero-native-tail conclusion is drawn.

The explicit endpoint `β=26`, `N=3`, `r=s=2`, `d=0` uses equality in both
rate-scale hypotheses. It is positive-cutoff evidence that the two budgets can
be used at one non-extremal band, not a lower bound for the physical tail.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget.Client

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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- On the actual balanced plane at the common cutoff, the south, west, and
native two-edge diagonal residual representatives hold simultaneously on one
fair-phase product-law event. -/
theorem balancedPlane_augmentedOmittedNegThree_commonCutoff
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E) (hβ : 18 < E.beta)
    (r s : ℝ) :
    let N := leastNativeCommonDyadicCutoff hβ r s
    ∀ᵐ a ∂law P.model,
      (augmentedOmittedNegYLp P.model E hradius (by linarith : 10 < E.beta) N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N)) a =
          augmentedOmittedIncrement (balancedPlaneNativeAugmentedField P E hradius N)
            (-step 1) a ∧
      (augmentedOmittedNegXLp P.model E hradius (by linarith : 10 < E.beta) N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N)) a =
          augmentedOmittedIncrement (balancedPlaneNativeAugmentedField P E hradius N)
            (-step 0) a ∧
      (augmentedOmittedNegDiagonalLp P.model E hradius (by linarith : 10 < E.beta) N
        (balancedPlaneNativeAugmentedField P E hradius N)
        (balancedPlaneNativeAugmentedDictionary P E hradius N)) a =
          augmentedOmittedIncrement (balancedPlaneNativeAugmentedField P E hradius N)
            (-(step 0 + step 1)) a := by
  dsimp only
  exact coeFn_augmentedOmittedNegThree P.model E hradius (by linarith) _ _ _

/-- The actual balanced-plane joint-carrier `N2` budget and the phase `N4`
budget at one common deterministic cutoff and one canonical dictionary. -/
theorem balancedPlane_augmentedCelmass2_hN2_hN4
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
    (4 * (r * s * augmentedCelmass2N2xi P.model E hradius
      (by linarith : 10 < E.beta) N
      (balancedPlaneNativeAugmentedField P E hradius N)
      (balancedPlaneNativeAugmentedDictionary P E hradius N)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseCelmass2N4 P.model E hradius hβ N F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  dsimp only
  simpa only [balancedPlaneNativeAugmentedField, balancedPlaneNativeAugmentedDictionary,
    balancedPlaneNativePhaseDictionary, cumulativeAugmentedFaceField,
    nativeAugmentedCumulativeCutoffDictionary] using
    (augmentedCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
      P.model E hradius hβ
      (cumulativeNormalizedPhaseField P.model
        (actualOddFiniteField P.model E hradius)
        (leastNativeCommonDyadicCutoff hβ r s))
      (balancedPlaneNativePhaseDictionary P E hradius
        (leastNativeCommonDyadicCutoff hβ r s))
      p hp hν hr hs hd)

/-- Positive-cutoff endpoint client on the actual balanced plane. At arm
exponent twenty-six both inverse native rates equal two, so `N=3` and
`r=s=2` satisfy the two scale inequalities by `8 ≤ 8`. The axis datum has
unit norm and literal weight three. -/
theorem balancedPlane_augmentedCelmass2_beta26_bandThree
    (P : BalancedPlaneLimit)
    (E : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model E)
    (hβ : 18 < E.beta) (hE : E.beta = 26) :
    let F := cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) 3
    let C := balancedPlaneNativePhaseDictionary P E hradius 3
    (4 * (2 * 2 * augmentedCelmass2N2xi P.model E hradius
      (by linarith : 10 < E.beta) 3
      (balancedPlaneNativeAugmentedField P E hradius 3)
      (balancedPlaneNativeAugmentedDictionary P E hradius 3)
      (FiniteCell.pair axisDatumVector (2 • axisDatumVector))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor 26) * (2 * 0 + (2 : ℝ)⁻¹)) ∧
    ((256 / (1 : ℝ)) * (2 * 2 * phaseCelmass2N4 P.model E hradius hβ 3 F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant 1 26 * (2 * 0 + (2 : ℝ)⁻¹)) := by
  dsimp only
  have hβ14 : 14 ≤ E.beta := by linarith
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg _
  have hC2 : 16 * datumWeight (WithLp.fst
      (FiniteCell.pair axisDatumVector (2 • axisDatumVector))) ^ 2 *
      dyadicIncrementSecondFactor E.beta ≤
      160 * dyadicIncrementSecondFactor E.beta := by
    change 16 * datumWeight axisDatumVector ^ 2 *
      dyadicIncrementSecondFactor E.beta ≤ _
    rw [datumWeight_axisDatumVector]
    nlinarith
  have h2 := augmentedCelmass2_hN2_of_dyadic_scale
    P.model E hradius hβ14 3
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) 3)
    (balancedPlaneNativePhaseDictionary P E hradius 3)
    (FiniteCell.pair axisDatumVector (2 • axisDatumVector))
    (r := 2) (s := 2) (d := 0) (C2 := 160 * dyadicIncrementSecondFactor E.beta)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC2
  have hscale4 : (2 : ℝ) * 2 ^ 2 ≤
      ((dyadicIncrementFourthRate E.beta)⁻¹) ^ (3 : ℕ) := by
    rw [hE, dyadicIncrementFourthRate_twentySix]
    norm_num
  have h4 := phaseCelmass2_hN4_of_rate_scale
    P.model E hradius hβ 3
    (cumulativeNormalizedPhaseField P.model
      (actualOddFiniteField P.model E hradius) 3)
    (balancedPlaneNativePhaseDictionary P E hradius 3)
    (ν := 1) (r := 2) (s := 2) (d := 0)
    (B4 := phaseNativeFourthBudgetConstant 1 E.beta)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hscale4 le_rfl
  constructor
  · simpa only [balancedPlaneNativeAugmentedField, balancedPlaneNativeAugmentedDictionary,
      balancedPlaneNativePhaseDictionary, cumulativeAugmentedFaceField,
      nativeAugmentedCumulativeCutoffDictionary, hE] using h2
  · simpa only [hE] using h4

/-- The fourth-moment target in the explicit endpoint is genuinely positive;
this is a non-vacuity check for the budget constant, not for a native tail. -/
theorem phaseNativeFourthBudgetConstant_one_twentySix_bandTwo_pos :
    0 < phaseNativeFourthBudgetConstant 1 26 * (2 * 0 + (2 : ℝ)⁻¹) := by
  exact mul_pos
    (phaseNativeFourthBudgetConstant_pos (by norm_num) (by norm_num)) (by norm_num)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget.Client

#check @balancedPlane_augmentedOmittedNegThree_commonCutoff
#check @balancedPlane_augmentedCelmass2_hN2_hN4
#check @balancedPlane_augmentedCelmass2_beta26_bandThree
#check @phaseNativeFourthBudgetConstant_one_twentySix_bandTwo_pos

#print axioms balancedPlane_augmentedOmittedNegThree_commonCutoff
#print axioms balancedPlane_augmentedCelmass2_hN2_hN4
#print axioms balancedPlane_augmentedCelmass2_beta26_bandThree
#print axioms phaseNativeFourthBudgetConstant_one_twentySix_bandTwo_pos
