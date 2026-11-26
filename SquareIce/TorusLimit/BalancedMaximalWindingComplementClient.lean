import SquareIce.TorusLimit.BalancedMaximalWindingComplement
import SquareIce.TorusLimit.BalancedCommonClusterClient

/-!
# Sharp two-torus client for the maximal-winding complement bound

At size two the two maximal-winding striped sectors exhaust the four balanced
configurations outside both zero winding.  Thus the general lower bound from
`BalancedMaximalWindingComplement` evaluates to exactly `2/5`, the already
computed actual complementary-winding probability.  This sharp finite check
does not assert that the bound is sharp at larger sizes or has a nonzero limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- The injected maximal-winding proportion at size two is exactly `2/5`. -/
theorem twoTorus_maximalWindingRatio :
    (2 * Nat.choose (2 * (0 + 1)) (0 + 1) : ℝ) /
      Fintype.card (BalancedEnvironment (2 * (0 + 1))) = 2 / 5 := by
  norm_num [card_balancedEnvironment_two]

/-- The general maximal-winding lower bound is exactly the actual
complementary-winding probability on the two-torus. -/
theorem twoTorus_maximalWindingRatio_eq_actualComplementProbability :
    (2 * Nat.choose (2 * (0 + 1)) (0 + 1) : ℝ) /
        Fintype.card (BalancedEnvironment (2 * (0 + 1))) =
      (balancedProbability 0 : Measure Environment).real
        (horizontalPeriodZero (2 * (0 + 1)))ᶜ := by
  rw [twoTorus_maximalWindingRatio,
    twoTorusBalancedHorizontalPeriodComplementProbability]

end

end SquareIce.TorusLimit
