import SquareIce.TorusLimit.BalancedDiagonalUniformity
import SquareIce.TorusLimit.OrderedBalancedSliceEstimateClient

/-!
# Actual-object clients for the balanced diagonal uniformity results

The first example evaluates the actual unconditioned two-torus probability and
checks the new square/rectangle bridge. The second consumes the exact uniform
slice-floor premises and returns the existing full E1 model. Neither example
constructs a raw rectangular limit or an asymptotic family of geometric slices.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.BalancedDiagonalUniformity.Client

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate

noncomputable section

/-- At `k = 0`, the exact existing `10/18` count gives the new even-square
vertical-period probability. This is a finite check, not asymptotic evidence. -/
theorem evenSquare_zero :
    evenTorusVerticalPeriodProbability 0 = 5 / 9 := by
  rw [← rectBalancedProbability_evenSquare 0]
  convert OrderedBalancedSliceEstimate.Client.rectBalancedProbability_two using 1

/-- A full-E1 client retaining the raw rectangular limit and every finite native
slice premise. The returned law is the same raw rectangular limit law. -/
theorem full_e1
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    let E := E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor
      H S hε0 hε1 hsub hcond
    E.law = H.law ∧ Tendsto balancedProbability atTop (𝓝 E.law) := by
  intro E
  exact ⟨rfl, E.limit⟩

end

end SquareIce.TorusLimit.BalancedDiagonalUniformity.Client

#check @SquareIce.TorusLimit.rectBalancedProbability_square_finiteVolume
#check @SquareIce.TorusLimit.rectBalancedProbability_evenSquare
#check @SquareIce.TorusLimit.one_sub_pow_le_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
#check @SquareIce.TorusLimit.tendsto_evenTorusVerticalPeriodProbability_of_uniform_slice_floor
#check @SquareIce.TorusLimit.balanced_tendsto_of_rectangularLimit_of_uniform_slice_floor
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_uniform_slice_floor
#check @SquareIce.TorusLimit.exists_accelerated_diagonal_rectBalancedProbability
#check @SquareIce.TorusLimit.tendsto_rectBalancedProbabilityMeasure_of_probability_tendsto_one
#check @SquareIce.TorusLimit.exists_accelerated_diagonal_balancedLimit
#check @SquareIce.TorusLimit.BalancedDiagonalUniformity.Client.evenSquare_zero
#check @SquareIce.TorusLimit.BalancedDiagonalUniformity.Client.full_e1

#print axioms SquareIce.TorusLimit.BalancedDiagonalUniformity.Client.evenSquare_zero
#print axioms SquareIce.TorusLimit.BalancedDiagonalUniformity.Client.full_e1
