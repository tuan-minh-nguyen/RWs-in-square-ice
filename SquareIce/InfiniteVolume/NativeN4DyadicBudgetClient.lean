/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeN4DyadicBudget
import SquareIce.InfiniteVolume.NativeCelmass2N4BridgeClient

/-!
# Numerical and actual-native clients of the fourth dyadic budget

The least common cutoff is tested at the endpoint rate `1/2`, where its value
at `r=s=2` is exactly four.  A nonzero scalar budget is evaluated exactly.
The final non-vacuity statement combines the strictly positive new constant
with the existing nonzero complexified actual native increment.  This is not
an instance of the crossing-arm interface or a changing-cell dictionary.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget
open SquareIce.FiniteOrbitExample

noncomputable section

/-- At exponent twenty-six the two inverse native rates coincide. -/
theorem nativeCommonDyadicBase_twentySix :
    nativeCommonDyadicBase 26 = 2 := by
  unfold nativeCommonDyadicBase
  rw [dyadicIncrementFourthRate_twentySix]
  norm_num

/-- At `r=s=2`, the common least cutoff is `N=4`: the threshold is eight and
powers two and three do not strictly exceed it, while `2^4=16` does. -/
theorem leastNativeCommonDyadicCutoff_twentySix_two_two :
    leastNativeCommonDyadicCutoff (β := 26) (by norm_num) 2 2 = 4 := by
  unfold leastNativeCommonDyadicCutoff
  apply (Nat.find_eq_iff
    (exists_nativeCommonDyadicCutoff (β := 26) (by norm_num) 2 2)).2
  constructor
  · norm_num [nativeCommonDyadicBase, dyadicIncrementFourthRate_twentySix]
  · intro m hm
    interval_cases m <;>
      norm_num [nativeCommonDyadicBase, dyadicIncrementFourthRate_twentySix]

/-- The least-cutoff client really uses inverse-rate radius sixteen. -/
theorem leastNativeCommonDyadicCutoff_twentySix_two_two_scales :
    (2 : ℝ) * 2 ^ 2 ≤ (2 : ℝ) ^ 4 ∧
    (2 : ℝ) * 2 ^ 2 ≤ ((dyadicIncrementFourthRate 26)⁻¹) ^ 4 := by
  rw [dyadicIncrementFourthRate_twentySix]
  norm_num

/-- Nonzero generic scalar client with `q=1/2`, `N=4`, `K=4`, `r=s=2`, and
`B4=2304*4^2=36864`. -/
theorem numeric_nativeFourth_amplitude_sq_le :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (4 / (16 : ℝ)))) ^ 2 ≤
      36864 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply nativeFourth_amplitude_sq_le_of_dyadic_scale
    (ν := 1) (r := 2) (s := 2) (d := 0) (R := 16) (K := 4) (B4 := 36864)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The nonzero scalar client's left side is exactly `2304`. -/
theorem numeric_nativeFourth_amplitude_value :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * (4 / (16 : ℝ)))) ^ 2 = 2304 := by
  norm_num

/-- The actual native-tail formula at the endpoint rate has denominator
sixteen after four bands. -/
theorem nativeShiftedTailBound4_twentySix_four :
    nativeShiftedTailBound4 26 4 = dyadicIncrementFourthFactor 26 / 16 := by
  rw [nativeShiftedTailBound4_twentySix]
  norm_num

/-- Instantiation of the native scalar budget before adding any dictionary or
crossing-arm assumption: the left side uses the literal native tail. -/
theorem numeric_nativeFourth_hbudget_twentySix_four :
    (256 / (1 : ℝ)) * (2 * 2 * (3 * nativeShiftedTailBound4 26 4)) ^ 2 ≤
      nativeFourthBudgetConstant 1 26 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply nativeFourth_hbudget_of_rate_scale
    (β := 26) (ν := 1) (r := 2) (s := 2) (d := 0)
    (B4 := nativeFourthBudgetConstant 1 26) (by norm_num) (by norm_num) 4
    (by norm_num) (by norm_num) (by norm_num) _ le_rfl
  rw [dyadicIncrementFourthRate_twentySix]
  norm_num

/-- The endpoint budget constant is nonzero, not an empty-parameter collapse. -/
theorem nativeFourthBudgetConstant_one_twentySix_ne_zero :
    nativeFourthBudgetConstant 1 26 ≠ 0 :=
  ne_of_gt (nativeFourthBudgetConstant_pos (by norm_num) (by norm_num))

/-- Non-vacuity against the existing actual square-ice orbit: its native
complexified increment is nonzero, independently of the new nonzero budget
normalization.  No intended full-plane law or crossing-arm instance is asserted. -/
theorem actual_native_increment_and_nonzero_budget :
    complexifyLp4 (normalizedIncrementLp4 actualBand seed) ≠ 0 ∧
      nativeFourthBudgetConstant 1 26 ≠ 0 := by
  exact ⟨NativeCelmass2N4.Client.complexified_nativeIncrementLp4_ne_zero,
    nativeFourthBudgetConstant_one_twentySix_ne_zero⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeCommonDyadicBase_twentySix
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.leastNativeCommonDyadicCutoff_twentySix_two_two
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.leastNativeCommonDyadicCutoff_twentySix_two_two_scales
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_amplitude_sq_le
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_amplitude_value
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeShiftedTailBound4_twentySix_four
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_hbudget_twentySix_four
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeFourthBudgetConstant_one_twentySix_ne_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.actual_native_increment_and_nonzero_budget
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeCommonDyadicBase_twentySix
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.leastNativeCommonDyadicCutoff_twentySix_two_two
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.leastNativeCommonDyadicCutoff_twentySix_two_two_scales
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_amplitude_sq_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_amplitude_value
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeShiftedTailBound4_twentySix_four
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.numeric_nativeFourth_hbudget_twentySix_four
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.nativeFourthBudgetConstant_one_twentySix_ne_zero
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.DyadicBudget.Client.actual_native_increment_and_nonzero_budget
