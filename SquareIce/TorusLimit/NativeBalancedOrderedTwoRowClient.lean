import SquareIce.TorusLimit.NativeBalancedOrderedTwoRow

/-! Evaluations of the nonempty native two-row ordered slices. These are finite
rectangular checks only, not a raw rectangular or full-plane limit. -/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedOrderedTwoRow.Client

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.TorusLimit.NativeBalancedOrderedTwoRow

noncomputable section

/-- On the actual `2 × 2` torus the first (and penultimate) conditional
probability is exactly `1/9`. -/
theorem two_by_two_early_conditional :
    ((rectUniformMeasure 2 2)[|(sliceUnion (orderedSlices 1) 0)ᶜ]).real
      (orderedSlices 1 0) = 1 / 9 := by
  simpa using orderedSlices_penultimate_conditional 0

/-- On the actual `2 × 2` torus the terminal conditional probability is `1/2`. -/
theorem two_by_two_terminal_conditional :
    ((rectUniformMeasure 2 2)[|(sliceUnion (orderedSlices 1) 1)ᶜ]).real
      (orderedSlices 1 1) = 1 / 2 := by
  simpa using orderedSlices_terminal_conditional 1

/-- The two active events exhaust the actual `2 × 2` balanced sector. -/
theorem two_by_two_slices_eq_balanced :
    sliceUnion (orderedSlices 1) 2 = {ω | RectBalanced ω} := by
  simpa using sliceUnion_orderedSlices_terminal 1

/-- Positive terminal mass on the actual `2 × 2` torus: `8` configurations. -/
theorem two_by_two_terminal_card :
    stateCard 1 (orderedSlices 1 1) = 8 := by
  rw [card_orderedSlices_terminal]
  norm_num

/-- All active two-row slices have positive mass, uniformly in size. -/
theorem all_active_slices_pos {n j : ℕ} (hj : j < n + 1) :
    0 < stateCard n (orderedSlices n j) :=
  stateCard_orderedSlices_pos hj

/-- The elementary geometric consequence at the `2 × 2` cell. -/
theorem two_by_two_slice_product_lower_bound :
    (17 / 81 : ℝ) ≤ rectBalancedProbability 2 2 := by
  have h := one_sub_eight_ninths_pow_le_rectBalancedProbability_twoRow 1
  norm_num at h ⊢
  exact h

end

end SquareIce.TorusLimit.NativeBalancedOrderedTwoRow.Client
