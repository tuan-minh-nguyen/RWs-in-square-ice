/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.NativeWindingConditioningDefect
import SquareIce.TorusLimit.BalancedCenteredDensityComparisonClient

/-!
# Optimal two-torus winding-conditioning coefficients

This is a client of the volume-indexed defect theorem on the actual nonzero
balanced two-torus law. Since `p₀ = 3/5`, no coefficient smaller than `6/25`
bounds every charged cylinder defect, and no coefficient smaller than `2/5`
bounds every difference between the balanced and both-zero-winding event
probabilities. Both optimality statements use the actual winding event, not a
vacuous or auxiliary measure.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeWindingConditioningDefect.Client

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Exact optimal charged coefficient on the actual two-torus. -/
theorem twoTorus_charged_defect_eq (c : ℝ) :
    (∀ C : Set Environment, MeasurableSet C →
      |balancedHorizontalPeriodIntersectionProbability 0 C -
        (balancedProbability 0 : Measure Environment).real C *
          balancedHorizontalPeriodProbability 0| ≤ c) ↔
      6 / 25 ≤ c := by
  constructor
  · intro h
    have hw := h (horizontalPeriodZero (2 * (0 + 1)))
      (measurableSet_horizontalPeriodZero (2 * (0 + 1)))
    rw [abs_balancedHorizontalPeriodIntersectionProbability_self_sub_mul,
      twoTorusBalancedHorizontalPeriodProbability] at hw
    norm_num at hw ⊢
    exact hw
  · intro hc C hC
    calc
      |balancedHorizontalPeriodIntersectionProbability 0 C -
          (balancedProbability 0 : Measure Environment).real C *
            balancedHorizontalPeriodProbability 0| ≤
          balancedHorizontalPeriodProbability 0 *
            (1 - balancedHorizontalPeriodProbability 0) :=
        abs_balancedHorizontalPeriodIntersectionProbability_sub_mul_le 0 C hC
      _ = 6 / 25 := by
        rw [twoTorusBalancedHorizontalPeriodProbability]
        norm_num
      _ ≤ c := hc

/-- Exact optimal uniform coefficient between the actual balanced and
both-zero-winding two-torus laws. -/
theorem twoTorus_conditioned_defect_eq (c : ℝ) :
    (∀ C : Set Environment, MeasurableSet C →
      |(zeroWindingProbability 0 : Measure Environment).real C -
        (balancedProbability 0 : Measure Environment).real C| ≤ c) ↔
      2 / 5 ≤ c := by
  have hself :
      |(zeroWindingProbability 0 : Measure Environment).real
          (horizontalPeriodZero (2 * (0 + 1))) -
        (balancedProbability 0 : Measure Environment).real
          (horizontalPeriodZero (2 * (0 + 1)))| = 2 / 5 := by
    rw [zeroWindingProbability_real_horizontalPeriod_sub_balanced,
      twoTorusBalancedHorizontalPeriodProbability]
    norm_num
  constructor
  · intro h
    have hw := h (horizontalPeriodZero (2 * (0 + 1)))
      (measurableSet_horizontalPeriodZero (2 * (0 + 1)))
    rw [hself] at hw
    exact hw
  · intro hc C hC
    calc
      |(zeroWindingProbability 0 : Measure Environment).real C -
          (balancedProbability 0 : Measure Environment).real C| ≤
          1 - balancedHorizontalPeriodProbability 0 :=
        abs_zeroWindingProbability_real_sub_balanced_le 0 C hC
      _ = 2 / 5 := by
        rw [twoTorusBalancedHorizontalPeriodProbability]
        norm_num
      _ ≤ c := hc

/-- A fully explicit measurable nonzero charged client: the actual winding
 event itself, where the sharp `6/25` bound is realized. -/
theorem twoTorus_charged_defect_horizontalPeriod :
    |balancedHorizontalPeriodIntersectionProbability 0
        (horizontalPeriodZero (2 * (0 + 1))) -
      (balancedProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1))) *
        balancedHorizontalPeriodProbability 0| = 6 / 25 := by
  rw [abs_balancedHorizontalPeriodIntersectionProbability_self_sub_mul,
    twoTorusBalancedHorizontalPeriodProbability]
  norm_num

end

end SquareIce.TorusLimit.NativeWindingConditioningDefect.Client
