/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardRightAnchorBudget
import SquareIce.Probability.OriginalBackwardRightChannelObstruction

set_option autoImplicit false
set_option warningAsError true

/-! Native square-ice client of the absolute right-anchor budget. -/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardRightAnchorBudgetClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardEndpointChannel
open SquareIce.Probability.OriginalBackwardRightChannelObstruction
open SquareIce.Probability.OriginalBackwardRightAnchorBudget
open SquareIce.CelisoReflection.GridTranspose

/-- On the all-plus one-jump family the absolute-left maximum is attained at
the terminal left value.  Unlike the earlier pair oscillation, this statistic
retains the absolute scale of both left endpoints. -/
lemma arrivalLeftMax_forwardPath {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ≥0) :
    qfbOriginalArrivalLeftMaxSqENN unitCurrent (allPlusEnvironment, θ)
      start (r + 1) 0 (forwardPath (r : ℝ)) =
        ENNReal.ofReal ‖(2 * (r : ℝ) + 1)‖ ^ 2 := by
  apply le_antisymm
  · apply partialSups_le
    intro j hj
    interval_cases j
    · simp only [NNReal.coe_add, NNReal.coe_one]
      rw [cellResidual_forwardPath_left_zero,
        ← ENNReal.ofReal_pow (norm_nonneg (2 * (r : ℝ))) 2,
        ← ENNReal.ofReal_pow (norm_nonneg (2 * (r : ℝ) + 1)) 2]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      nlinarith [r.coe_nonneg]
    · simp only [NNReal.coe_add, NNReal.coe_one]
      rw [cellResidual_forwardPath_left_one]
  · rw [← cellResidual_forwardPath_left_one (θ := θ) (start := start) (r := (r : ℝ))]
    exact le_partialSups_of_le
      (fun n => ENNReal.ofReal ‖qfbFiniteBackwardCellResidual unitCurrent
        (allPlusEnvironment, θ) start (forwardPath (r : ℝ)).2
        (qfbOriginalHorizonDuration ((r + 1 : ℝ≥0) : ℝ) (forwardPath (r : ℝ)).1 0) n
          (qfbOriginalHorizonDuration ((r + 1 : ℝ≥0) : ℝ) (forwardPath (r : ℝ)).1 0 n)‖ ^ 2)
      (by omega : 1 ≤ 0 + 1)

/-- The only signed jump in the same one-count family has square one. -/
lemma arrivalJumpMax_forwardPath {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbOriginalArrivalJumpMaxSqENN unitCurrent (allPlusEnvironment, θ)
      start 0 (forwardPath r) = 1 := by
  unfold qfbOriginalArrivalJumpMaxSqENN
  rw [partialSups_zero]
  have hj := qfbSignedJump_allPlus_unitCurrent (U := U) θ start
    (forwardPath r).2 (i := 0) rfl
  rw [hj]
  norm_num

/-- Radius-two native evaluation.  The right maximum is nine, the absolute-
left maximum is twenty-five, and the jump maximum is one.  The new general
budget instantiates to the nonvacuous numerical inequality `9 ≤ 2*25+2*1`.
This is a check of the right-anchor channel, not a probability estimate. -/
theorem native_right_anchor_budget_radius_two :
    qfbOriginalArrivalRightMaxSqENN unitCurrent
        (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
        0 3 0 (forwardPath 2) = 9 ∧
    qfbOriginalArrivalLeftMaxSqENN unitCurrent
        (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
        0 3 0 (forwardPath 2) = 25 ∧
    qfbOriginalArrivalJumpMaxSqENN unitCurrent
        (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
        0 0 (forwardPath 2) = 1 ∧
    (9 : ℝ≥0∞) ≤ 2 * (25 : ℝ≥0∞) + 2 * (1 : ℝ≥0∞) := by
  have hR := arrivalRightMax_forwardPath
    (U := squareRect 1 (by decide)) (θ := 0) (start := 0) (r := 2)
  have hL := arrivalLeftMax_forwardPath
    (U := squareRect 1 (by decide)) (θ := 0) (start := 0) (r := 2)
  have hJ := arrivalJumpMax_forwardPath
    (U := squareRect 1 (by decide)) (θ := 0) (start := 0) (r := 2)
  have hbudget := qfbOriginalArrivalRightMaxSqENN_le_absoluteLeft_add_jump
    unitCurrent
    (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
    0 3 0 (forwardPath 2)
  norm_num at hR hL hJ
  rw [hR, hL, hJ] at hbudget
  exact ⟨hR, hL, hJ, hbudget⟩

end
end SquareIce.Probability.OriginalBackwardRightAnchorBudgetClient
