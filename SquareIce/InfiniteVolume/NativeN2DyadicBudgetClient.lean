/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeN2DyadicBudget

/-!
# Numerical clients of the explicit native N2 dyadic budget

These are non-vacuity checks for the least cutoff, the datum weight, the true
native shifted-tail formula, and the scalar common-scale estimate. They do not
supply a finite-range dictionary or any changing-cell statistics.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget

noncomputable section

/-- A concrete nonzero coordinate datum. -/
noncomputable def axisDatumVector : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

theorem axisDatumVector_norm_sq : ‖axisDatumVector‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [axisDatumVector]

theorem datumWeight_axisDatumVector : datumWeight axisDatumVector = 3 := by
  norm_num [datumWeight, axisDatumVector]

/-- At `r=s=2`, the strict threshold is `r*s^2=8`; therefore the least
strictly larger power of two is `2^4=16`, not `2^3=8`. -/
theorem leastDyadicCutoff_two_two : leastDyadicCutoff 2 2 = 4 := by
  unfold leastDyadicCutoff
  apply (Nat.find_eq_iff (exists_dyadicCutoff 2 2)).2
  constructor
  · norm_num
  · intro m hm
    interval_cases m <;> norm_num

/-- The least-cutoff client genuinely uses radius sixteen. -/
theorem two_four_gt_eight_and_two_cube_le_eight :
    (2 : ℝ) * 2 ^ 2 < (2 : ℝ) ^ 4 ∧ (2 : ℝ) ^ 3 ≤ 2 * 2 ^ 2 := by
  norm_num

/-- Native-formula client at the boundary exponent fourteen. -/
theorem nativeShiftedTailBound_fourteen_four :
    nativeShiftedTailBound 14 4 ≤
      Real.sqrt (dyadicIncrementSecondFactor 14) / (2 : ℝ) ^ 4 := by
  exact nativeShiftedTailBound_le_sqrtFactor_div_two_pow (by norm_num) 4

/-- A nonzero scalar common-scale client with `r=s=2`, `W=3`, `K=4`, and
`R=16`. The generic scale theorem applies with `C2=576=4*3^2*4^2`. -/
theorem numeric_four_amplitude_sq_le :
    4 * (2 * 2 * (3 * (4 / (16 : ℝ)))) ^ 2 ≤
      576 * (2 * 0 + (2 : ℝ)⁻¹) := by
  apply four_amplitude_sq_le_of_dyadic_scale
    (r := 2) (s := 2) (d := 0) (R := 16) (W := 3) (K := 4) (C2 := 576)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The same client is genuinely nonzero: its unscaled left side is 36. -/
theorem numeric_amplitude_value :
    4 * (2 * 2 * (3 * (4 / (16 : ℝ)))) ^ 2 = 36 := by
  norm_num

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client

#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.axisDatumVector
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.axisDatumVector_norm_sq
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.datumWeight_axisDatumVector
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.leastDyadicCutoff_two_two
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.two_four_gt_eight_and_two_cube_le_eight
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.nativeShiftedTailBound_fourteen_four
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.numeric_four_amplitude_sq_le
#check @SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.numeric_amplitude_value

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.axisDatumVector
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.axisDatumVector_norm_sq
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.datumWeight_axisDatumVector
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.leastDyadicCutoff_two_two
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.two_four_gt_eight_and_two_cube_le_eight
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.nativeShiftedTailBound_fourteen_four
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.numeric_four_amplitude_sq_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget.Client.numeric_amplitude_value
