/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.Moments.NativePhaseCumulativeN4Bridge
import SquareIce.InfiniteVolume.Moments.NativeN4DyadicBudget

/-!
# Weighted phase-augmented native fourth-moment budget

The three phase-augmented omitted faces are measured in the actual complex
`L⁴` space on `Environment × Phase`. Their stream weights are all one; the
checkerboard datum weights belong to the separate `N2` forcing amplitude.
Each anchored residual costs two native origin tails. Consequently the
three-face bound is `3 * (2 * nativeShiftedTailBound4)`, and squaring the
common-scale estimate multiplies the scalar budget constant by four.

The common cutoff is the existing `leastNativeCommonDyadicCutoff`. The final
joint corollary uses the same phase dictionary for the augmented `N2` and `N4`
bounds. No scalar-to-phase covariance identity, changing-cell response,
`celiso`, or `hU4` assertion is made.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget

open SquareIce SquareIce.Environment CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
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
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

local instance phaseN4DyadicBudgetFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- The actual three-face stream amplitude on `Environment × Phase`. Unlike
`phaseCelmass2N2xi`, this `L⁴` stream coefficient has no datum multiplier. -/
noncomputable def phaseCelmass2N4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : ℝ :=
  ‖phaseOmittedNegYLp4 D E hradius hβ N F C‖ +
    ‖phaseOmittedNegXLp4 D E hradius hβ N F C‖ +
    ‖phaseOmittedNegDiagonalLp4 D E hradius hβ N F C‖

lemma phaseCelmass2N4_nonneg
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    0 ≤ phaseCelmass2N4 D E hradius hβ N F C := by
  unfold phaseCelmass2N4
  exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Exact native identification of all three augmented `L⁴` face norms. -/
theorem phaseCelmass2N4_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseCelmass2N4 D E hradius hβ N F C =
      ‖nativePhaseComplexTail4 D E hradius N (-step 1)‖ +
      ‖nativePhaseComplexTail4 D E hradius N (-step 0)‖ +
      ‖nativePhaseComplexTail4 D E hradius N (-(step 0 + step 1))‖ := by
  rw [phaseCelmass2N4, phaseOmittedNegYLp4_eq_native,
    phaseOmittedNegXLp4_eq_native, phaseOmittedNegDiagonalLp4_eq_native]

/-- The three-face augmented bound. The outer three counts the faces and the
inner two is the proved two-origin-tail transport loss on each phase anchor. -/
theorem phaseCelmass2N4_le_three_two_nativeShiftedTailBound4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseCelmass2N4 D E hradius hβ N F C ≤
      3 * (2 * nativeShiftedTailBound4 E.beta N) := by
  rw [phaseCelmass2N4_eq_native]
  let A := nativeShiftedTailBound4 E.beta N
  have hy := norm_nativePhaseComplexTail4_le D E hradius hβ N (-step 1)
  have hx := norm_nativePhaseComplexTail4_le D E hradius hβ N (-step 0)
  have hd := norm_nativePhaseComplexTail4_le D E hradius hβ N (-(step 0 + step 1))
  change ‖nativePhaseComplexTail4 D E hradius N (-step 1)‖ ≤ 2 * A at hy
  change ‖nativePhaseComplexTail4 D E hradius N (-step 0)‖ ≤ 2 * A at hx
  change ‖nativePhaseComplexTail4 D E hradius N (-(step 0 + step 1))‖ ≤ 2 * A at hd
  calc
    _ ≤ 2 * A + 2 * A + 2 * A := add_le_add (add_le_add hy hx) hd
    _ = 3 * (2 * A) := by ring

/-- Monotonicity of the squared common-scale coefficient. -/
theorem commonScale_phaseCelmass2N4_sq_le_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    {ν r s : ℝ} (hν : 0 < ν) (hrs : 0 ≤ r * s) :
    (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤
      (256 / ν) * (r * s * (3 * (2 * nativeShiftedTailBound4 E.beta N))) ^ 2 := by
  have hN := phaseCelmass2N4_le_three_two_nativeShiftedTailBound4
    D E hradius hβ N F C
  have hN0 := phaseCelmass2N4_nonneg D E hradius hβ N F C
  have htail0 : 0 ≤ 3 * (2 * nativeShiftedTailBound4 E.beta N) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (nativeShiftedTailBound4_nonneg hβ N))
  have hsq := (sq_le_sq₀ (mul_nonneg hrs hN0) (mul_nonneg hrs htail0)).mpr
    (mul_le_mul_of_nonneg_left hN hrs)
  exact mul_le_mul_of_nonneg_left hsq (div_nonneg (by norm_num) hν.le)

/-- Consumer retaining the remaining deterministic scale estimate explicitly. -/
theorem phaseCelmass2_hN4_of_native_budget
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    {ν r s B4 T : ℝ} (hν : 0 < ν) (hrs : 0 ≤ r * s)
    (hbudget : (256 / ν) *
      (r * s * (3 * (2 * nativeShiftedTailBound4 E.beta N))) ^ 2 ≤ B4 * T) :
    (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤
      B4 * T :=
  (commonScale_phaseCelmass2N4_sq_le_native_budget
    D E hradius hβ N F C hν hrs).trans hbudget

/-- The explicit phase-augmented counterpart of `nativeFourthBudgetConstant`.
The numerator is `4 * 2304 = 9216`: the anchored tail is doubled before the
three-face fourth-moment amplitude is squared. -/
noncomputable def phaseNativeFourthBudgetConstant (ν β : ℝ) : ℝ :=
  (9216 / ν) * (nativeFourthDyadicAmplitude β) ^ 2

theorem phaseNativeFourthBudgetConstant_eq_four_scalar (ν β : ℝ) :
    phaseNativeFourthBudgetConstant ν β = 4 * nativeFourthBudgetConstant ν β := by
  unfold phaseNativeFourthBudgetConstant nativeFourthBudgetConstant
  ring

theorem phaseNativeFourthBudgetConstant_pos {ν β : ℝ}
    (hν : 0 < ν) (hβ : 18 < β) : 0 < phaseNativeFourthBudgetConstant ν β := by
  unfold phaseNativeFourthBudgetConstant
  exact mul_pos (div_pos (by norm_num) hν)
    (sq_pos_of_pos (nativeFourthDyadicAmplitude_pos hβ))

theorem phaseNativeFourthBudgetConstant_nonneg {ν β : ℝ}
    (hν : 0 < ν) (hβ : 18 < β) : 0 ≤ phaseNativeFourthBudgetConstant ν β :=
  (phaseNativeFourthBudgetConstant_pos hν hβ).le

/-- Generic phase common-scale estimate. Its `9216` premise is proved from
the scalar `2304` estimate by setting the scalar amplitude to `2*K`. -/
theorem phaseFourth_amplitude_sq_le_of_dyadic_scale
    {ν r s d R K B4 : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hR : 0 < R) (hK : 0 ≤ K)
    (hscale : r * s ^ 2 ≤ R)
    (hB4 : (9216 / ν) * K ^ 2 ≤ B4) :
    (256 / ν) * (r * s * (3 * (2 * (K / R)))) ^ 2 ≤
      B4 * (s * d + s⁻¹) := by
  have hB4' : (2304 / ν) * (2 * K) ^ 2 ≤ B4 := by
    calc
      (2304 / ν) * (2 * K) ^ 2 = (9216 / ν) * K ^ 2 := by ring
      _ ≤ B4 := hB4
  simpa only [mul_div_assoc] using
    (nativeFourth_amplitude_sq_le_of_dyadic_scale
      (K := 2 * K) (B4 := B4) hν hr hs hd hR
      (mul_nonneg (by norm_num) hK) hscale hB4')

/-- Geometric native-tail budget before inserting a particular phase field and
path dictionary. -/
theorem phaseFourth_hbudget_of_rate_scale
    {β ν r s d B4 : ℝ} (hβ : 18 < β) (hν : 0 < ν)
    (N : ℕ) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ ((dyadicIncrementFourthRate β)⁻¹) ^ N)
    (hB4 : phaseNativeFourthBudgetConstant ν β ≤ B4) :
    (256 / ν) * (r * s * (3 * (2 * nativeShiftedTailBound4 β N))) ^ 2 ≤
      B4 * (s * d + s⁻¹) := by
  let q := dyadicIncrementFourthRate β
  let K := nativeFourthDyadicAmplitude β
  have hq : 0 < q := dyadicIncrementFourthRate_pos β
  have hR : 0 < (q⁻¹) ^ N := pow_pos (inv_pos.mpr hq) N
  have htail : 2 * nativeShiftedTailBound4 β N = (2 * K) / (q⁻¹) ^ N := by
    rw [nativeShiftedTailBound4_eq_dyadicAmplitude_mul_rate_pow hβ]
    simp only [K, q, div_eq_mul_inv, inv_pow, inv_inv]
    ring
  rw [htail]
  have hB4' : (9216 / ν) * K ^ 2 ≤ B4 := by
    simpa only [phaseNativeFourthBudgetConstant, K] using hB4
  simpa only [K, mul_div_assoc] using
    (phaseFourth_amplitude_sq_le_of_dyadic_scale
      (K := K) (B4 := B4) hν hr hs hd hR
      (nativeFourthDyadicAmplitude_nonneg hβ) hscale hB4')

/-- Actual augmented `hN4` estimate at any valid fourth-moment rate scale. -/
theorem phaseCelmass2_hN4_of_rate_scale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    {ν r s d B4 : ℝ} (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ ((dyadicIncrementFourthRate E.beta)⁻¹) ^ N)
    (hB4 : phaseNativeFourthBudgetConstant ν E.beta ≤ B4) :
    (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ N F C) ^ 2 ≤
      B4 * (s * d + s⁻¹) := by
  apply phaseCelmass2_hN4_of_native_budget D E hradius hβ N F C hν
    (mul_nonneg hr.le (zero_le_one.trans hs))
  exact phaseFourth_hbudget_of_rate_scale hβ hν N hr hs hd hscale hB4

/-- Deterministic common-cutoff augmented `hN4` specialization. -/
theorem phaseCelmass2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F
      (leastNativeCommonDyadicCutoff hβ r s))
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ
      (leastNativeCommonDyadicCutoff hβ r s) F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹) := by
  exact phaseCelmass2_hN4_of_rate_scale D E hradius hβ _ F C hν hr hs hd
    (leastNativeCommonDyadicCutoff_fourth_scale hβ r s) le_rfl

/-- Both actual augmented omitted-stream budgets at one dictionary and cutoff.
The `160` in the first component is `4 * 40`, while the second constant is
`4 * nativeFourthBudgetConstant`; both fourfold losses are derived from the
same two-origin-tail transport, not assumed as new scalar covariance laws. -/
theorem phaseCelmass2_hN2_hN4_of_leastNativeCommonDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    {ν r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F
      (leastNativeCommonDyadicCutoff hβ r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hν : 0 < ν) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    (4 * (r * s * phaseCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      (leastNativeCommonDyadicCutoff hβ r s) F C
      (FiniteCell.pair p (s • p))) ^ 2 ≤
      (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹)) ∧
    ((256 / ν) * (r * s * phaseCelmass2N4 D E hradius hβ
      (leastNativeCommonDyadicCutoff hβ r s) F C) ^ 2 ≤
      phaseNativeFourthBudgetConstant ν E.beta * (s * d + s⁻¹)) := by
  constructor
  · apply phaseCelmass2_hN2_of_dyadic_scale D E hradius (by linarith : 14 ≤ E.beta)
      _ F C (FiniteCell.pair p (s • p)) hr hs hd
      (leastNativeCommonDyadicCutoff_second_scale hβ r s)
    have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
      dyadicIncrementSecondFactor_nonneg _
    have hweight := datumWeight_sq_le_ten hp
    change 16 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hweight hF]
  · exact phaseCelmass2_hN4_of_leastNativeCommonDyadicCutoff
      D E hradius hβ F C hν hr hs hd

/-- Endpoint constant at fourth rate one half, displaying the fourfold loss. -/
theorem phaseNativeFourthBudgetConstant_twentySix (ν : ℝ) :
    phaseNativeFourthBudgetConstant ν 26 =
      (9216 / ν) * (dyadicIncrementFourthFactor 26) ^ 2 := by
  unfold phaseNativeFourthBudgetConstant
  rw [nativeFourthDyadicAmplitude_twentySix]

/-- At `N=0`, `r=s=1`, `d=0`, the augmented deterministic estimate is an
identity. This checks both the face factor three and the anchored factor two. -/
theorem phaseFourth_hbudget_twentySix_zero {ν : ℝ} (hν : 0 < ν) :
    (256 / ν) * ((1 : ℝ) * 1 *
      (3 * (2 * nativeShiftedTailBound4 26 0))) ^ 2 =
      phaseNativeFourthBudgetConstant ν 26 * (1 * 0 + (1 : ℝ)⁻¹) := by
  rw [nativeShiftedTailBound4_twentySix]
  rw [phaseNativeFourthBudgetConstant_twentySix]
  norm_num
  field_simp [hν.ne']
  ring

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4.DyadicBudget
