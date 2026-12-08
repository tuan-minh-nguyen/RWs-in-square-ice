import SquareIce.Probability.FullCellResidualCombinatorics

set_option warningAsError true
set_option autoImplicit false

/-!
# Concrete checks on the actual full-cell normalized phase law

Unlike an abstract toy mixture, these examples evaluate cardinality and total
excluded-mass formulas for `excludedCellPhaseContribution` itself.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics.Client

open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics

noncomputable section

/-- At the minimally permitted nontrivial width, exactly one residual is deep. -/
theorem good_card_4_1 (hM : 2 * 1 + 2 ≤ 4) :
    (goodFullCellResidualFinset 4 1 hM).card = 1 := by
  rw [goodFullCellResidualFinset_card]
  norm_num

/-- The other fifteen residuals are genuinely excluded, not silently treated
as good phases with a mixing bound. -/
theorem excluded_card_4_1 (hM : 2 * 1 + 2 ≤ 4) :
    (excludedFullCellResidualFinset 4 1 hM).card = 15 := by
  rw [excludedFullCellResidualFinset_card]
  norm_num

/-- Exact excluded mass on the actual normalized four-source full-cell law. -/
theorem excludedCellPhaseContribution_univ_4_2_1 (hM : 2 * 1 + 2 ≤ 4) :
    excludedCellPhaseContribution 4 2 1 hM 0 0 Set.univ = (15 / 16 : ℝ) := by
  rw [excludedCellPhaseContribution_univ_eq_excluded_card_div,
    excludedFullCellResidualFinset_card]
  norm_num

/-- The corresponding existing density and correction are respectively
`1/16` and `15/16`. -/
theorem density_4_1 : fixedCellResidualDensity 4 1 = (1 / 16 : ℝ) := by
  norm_num [fixedCellResidualDensity]

theorem one_sub_density_4_1 (hM : 2 * 1 + 2 ≤ 4) :
    1 - fixedCellResidualDensity 4 1 =
      ((excludedFullCellResidualFinset 4 1 hM).card : ℝ) / ((4 ^ 2 : ℕ) : ℝ) := by
  rw [one_sub_fixedCellResidualDensity_eq_excluded_card_div]

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics.Client
