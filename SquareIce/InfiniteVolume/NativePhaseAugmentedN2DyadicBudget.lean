/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseN4DyadicBudget
import SquareIce.InfiniteVolume.NativePhaseAugmentedBoundedBridge

/-!
# Joint-carrier native `N2` dyadic budget

The amplitude below is built directly from the literal full-height-minus-
cutoff increments on `Environment × Phase`. Its three `L²` elements use one
product-law dictionary, rather than three sectionwise laws. We identify the
amplitude with the established phase amplitude and so obtain the native
second-moment budget at the same common cutoff as the phase `N4` budget.

No finite-range replacement, changing-cell response, `celiso`, or QIP claim
is made. The crossing-arm, radius, exponent, unit-datum, scale, and defect
hypotheses remain explicit.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- The three-face forcing amplitude of the literal omitted increments on the
fair phase-augmented product law. The south/west and diagonal weights are
those of the native cell response; no average over phase sections is inserted. -/
noncomputable def augmentedCelmass2N2xi
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) : ℝ :=
  let xi := fun i => (WithLp.fst P).ofLp i
  |xi 0 + xi 1| *
      (‖augmentedOmittedNegYLp D E hradius hβ N G C‖ +
        ‖augmentedOmittedNegXLp D E hradius hβ N G C‖) +
    |xi 0 - xi 1| * ‖augmentedOmittedNegDiagonalLp D E hradius hβ N G C‖

/-- All three native `L²` response elements have their literal omitted-
increment representatives simultaneously on one product-law event. -/
theorem coeFn_augmentedOmittedNegThree
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N) :
    ∀ᵐ a ∂law D,
      (augmentedOmittedNegYLp D E hradius hβ N G C) a =
          augmentedOmittedIncrement G (-step 1) a ∧
      (augmentedOmittedNegXLp D E hradius hβ N G C) a =
          augmentedOmittedIncrement G (-step 0) a ∧
      (augmentedOmittedNegDiagonalLp D E hradius hβ N G C) a =
          augmentedOmittedIncrement G (-(step 0 + step 1)) a := by
  unfold augmentedOmittedNegYLp augmentedOmittedNegXLp augmentedOmittedNegDiagonalLp
  filter_upwards [
    coeFn_augmentedOmittedIncrementLp D E hradius hβ N G C.negYPath C.negY_gradient,
    coeFn_augmentedOmittedIncrementLp D E hradius hβ N G C.negXPath C.negX_gradient,
    coeFn_augmentedOmittedIncrementLp D E hradius hβ N G C.negDiagonalPath
      C.negDiagonal_gradient] with a hY hX hD
  exact ⟨hY, hX, hD⟩

lemma augmentedCelmass2N2xi_nonneg
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) :
    0 ≤ augmentedCelmass2N2xi D E hradius hβ N G C P := by
  unfold augmentedCelmass2N2xi
  dsimp only
  positivity

/-- Direct product-law native bound. The retained factor two is the proved
cost of the two phase-anchor transports for each omitted increment. -/
theorem augmentedCelmass2N2xi_le_native_weight_mul_two_tailBound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (G : AugmentedBoundedCovariantFaceField)
    (C : AugmentedCumulativeCutoffDictionary D G N)
    (P : FiniteCell.Datum2) :
    augmentedCelmass2N2xi D E hradius hβ N G C P ≤
      datumWeight (WithLp.fst P) * (2 * nativeShiftedTailBound E.beta N) := by
  rw [augmentedCelmass2N2xi, augmentedOmittedNegYLp_eq_native,
    augmentedOmittedNegXLp_eq_native, augmentedOmittedNegDiagonalLp_eq_native]
  dsimp only
  let xi := fun i => (WithLp.fst P).ofLp i
  let A := nativeShiftedTailBound E.beta N
  have hy := norm_nativePhaseComplexTail_le D E hradius hβ N (-step 1)
  have hx := norm_nativePhaseComplexTail_le D E hradius hβ N (-step 0)
  have hd := norm_nativePhaseComplexTail_le D E hradius hβ N (-(step 0 + step 1))
  change ‖nativePhaseComplexTail D E hradius N (-step 1)‖ ≤ 2 * A at hy
  change ‖nativePhaseComplexTail D E hradius N (-step 0)‖ ≤ 2 * A at hx
  change ‖nativePhaseComplexTail D E hradius N (-(step 0 + step 1))‖ ≤ 2 * A at hd
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  calc
    _ ≤ |xi 0 + xi 1| * (2 * A + 2 * A) + |xi 0 - xi 1| * (2 * A) := by gcongr
    _ = datumWeight (WithLp.fst P) * (2 * A) := by
      unfold datumWeight
      dsimp [xi]
      ring

/-- Reindexing a two-phase field and its dictionary preserves the forcing
amplitude exactly. Both expressions denote the same product-law native
`L²` tails. -/
theorem augmentedCelmass2N2xi_eq_phase
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (P : FiniteCell.Datum2) :
    augmentedCelmass2N2xi D E hradius hβ N
      (toAugmentedBoundedCovariantFaceField F)
      (PhaseCumulativeCutoffDictionary.toAugmented C) P =
      phaseCelmass2N2xi D E hradius hβ N F C P := by
  rw [augmentedCelmass2N2xi, phaseCelmass2N2xi,
    augmentedOmittedNegYLp_eq_native, augmentedOmittedNegXLp_eq_native,
    augmentedOmittedNegDiagonalLp_eq_native, phaseOmittedNegYLp_eq_native,
    phaseOmittedNegXLp_eq_native, phaseOmittedNegDiagonalLp_eq_native]

/-- Literal product-carrier `hN2` at any valid native second-moment rate
scale. -/
theorem augmentedCelmass2_hN2_of_dyadic_scale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (P : FiniteCell.Datum2) {r s d C2 : ℝ}
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ (2 : ℝ) ^ N)
    (hC2 : 16 * datumWeight (WithLp.fst P) ^ 2 *
      dyadicIncrementSecondFactor E.beta ≤ C2) :
    4 * (r * s * augmentedCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      N (toAugmentedBoundedCovariantFaceField F)
      (PhaseCumulativeCutoffDictionary.toAugmented C) P) ^ 2 ≤
      C2 * (s * d + s⁻¹) := by
  rw [augmentedCelmass2N2xi_eq_phase]
  exact phaseCelmass2_hN2_of_dyadic_scale D E hradius hβ N F C P hr hs hd hscale hC2

/-- Common-cutoff `hN2` for the literal product-carrier response amplitude. -/
theorem augmentedCelmass2_hN2_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F (leastNativeCommonDyadicCutoff hβ r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    4 * (r * s * augmentedCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      (leastNativeCommonDyadicCutoff hβ r s)
      (toAugmentedBoundedCovariantFaceField F)
      (PhaseCumulativeCutoffDictionary.toAugmented C)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  apply augmentedCelmass2_hN2_of_dyadic_scale D E hradius (by linarith : 14 ≤ E.beta)
    _ F C (FiniteCell.pair p (s • p)) hr hs hd
    (leastNativeCommonDyadicCutoff_second_scale hβ r s)
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg _
  have hweight := datumWeight_sq_le_ten hp
  change 16 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hweight hF]

/-- Both native stream budgets at one dictionary and cutoff, with `N2` now
applied to the literal joint-carrier omitted increments. -/
theorem augmentedCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F (leastNativeCommonDyadicCutoff hβ r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * augmentedCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      (leastNativeCommonDyadicCutoff hβ r s)
      (toAugmentedBoundedCovariantFaceField F)
      (PhaseCumulativeCutoffDictionary.toAugmented C)
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ
      (leastNativeCommonDyadicCutoff hβ r s) F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  constructor
  · exact augmentedCelmass2_hN2_of_leastNativeCommonDyadicCutoff
      D E hradius hβ F C p hp hr hs hd
  · exact phaseCelmass2_hN4_of_leastNativeCommonDyadicCutoff
      D E hradius hβ F C hν hr hs hd

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.DyadicBudget

#check @augmentedCelmass2N2xi
#check @coeFn_augmentedOmittedNegThree
#check @augmentedCelmass2N2xi_nonneg
#check @augmentedCelmass2N2xi_le_native_weight_mul_two_tailBound
#check @augmentedCelmass2N2xi_eq_phase
#check @augmentedCelmass2_hN2_of_dyadic_scale
#check @augmentedCelmass2_hN2_of_leastNativeCommonDyadicCutoff
#check @augmentedCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff

#print axioms augmentedCelmass2N2xi
#print axioms coeFn_augmentedOmittedNegThree
#print axioms augmentedCelmass2N2xi_nonneg
#print axioms augmentedCelmass2N2xi_le_native_weight_mul_two_tailBound
#print axioms augmentedCelmass2N2xi_eq_phase
#print axioms augmentedCelmass2_hN2_of_dyadic_scale
#print axioms augmentedCelmass2_hN2_of_leastNativeCommonDyadicCutoff
#print axioms augmentedCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
