import SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction
import SquareIce.TorusLimit.BalancedCenteredDensityComparisonClient

set_option autoImplicit false

/-!
# Two-torus client for the direct common-realization obstruction

On the actual balanced two-torus, the additional horizontal-zero-winding event
has probability `3/5`.  Its probability under the both-zero-winding law is
`1`, and the optimal uniform real-probability defect is therefore `2/5`.
These are explicit nonempty finite-volume data.  They do not determine any
large-scale limit or its mixing properties.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction

noncomputable section

/-- Exact conditioning and separating-event masses on the native two-torus. -/
theorem twoTorus_conditioning_mass_data :
    balancedHorizontalPeriodProbability 0 = 3 / 5 ∧
      (zeroWindingProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1))) = 1 ∧
      (balancedProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1))) = 3 / 5 := by
  exact ⟨twoTorusBalancedHorizontalPeriodProbability,
    zeroWindingProbability_real_horizontalPeriod 0,
    twoTorusBalancedHorizontalPeriodProbability⟩

/-- The general optimal defect evaluates to the nonzero native value `2/5`. -/
theorem twoTorus_optimal_uniform_defect :
    1 - balancedHorizontalPeriodProbability 0 = 2 / 5 := by
  rw [twoTorusBalancedHorizontalPeriodProbability]
  norm_num

/-- A single evaluated client records the actual event gap and proves that the
balanced and both-zero-winding two-torus laws are not interchangeable. -/
theorem twoTorus_no_direct_common_realization :
    |(zeroWindingProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1))) -
      (balancedProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1)))| = 2 / 5 ∧
      zeroWindingProbability 0 ≠ balancedProbability 0 := by
  constructor
  · rw [zeroWindingProbability_real_horizontalPeriod_sub_balanced,
      twoTorusBalancedHorizontalPeriodProbability]
    norm_num
  · exact zeroWindingProbability_ne_balancedProbability 0

end

end SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client

#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_conditioning_mass_data
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_optimal_uniform_defect
#check @SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_no_direct_common_realization
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_conditioning_mass_data
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_optimal_uniform_defect
#print axioms SquareIce.TorusLimit.NativeCommonPlaneRealizationObstruction.Client.twoTorus_no_direct_common_realization
