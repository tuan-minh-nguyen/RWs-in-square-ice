/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardRightChannelObstruction

set_option autoImplicit false
set_option warningAsError true

/-! Native square-ice client of the one-jump right/left obstruction. -/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardRightChannelObstructionClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardEndpointChannel
open SquareIce.Probability.OriginalBackwardStoppedRange
open SquareIce.Probability.OriginalBackwardRightChannelObstruction
open SquareIce.CelisoReflection.GridTranspose

/-- At the concrete radius-two good path, the right absolute value is nine
while the original arrival-left oscillation is one.  The realized count is
also exactly one, so this is a positive-count original-path witness. -/
theorem native_one_jump_right_nine_left_one_count_one :
    qfbOriginalArrivalRightMaxSqENN unitCurrent
        (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
        0 3 0 (forwardPath 2) = 9 ∧
    qfbOriginalArrivalLeftOscillationSqENN unitCurrent
        (allPlusEnvironment, (0 : GridOffset (squareRect 1 (by decide))))
        0 3 0 (forwardPath 2) = 1 ∧
    (realizedJumpClock (forwardPath (2 : ℝ)).1).count 3 = 1 := by
  have hr : (1 : ℝ) < 2 := by norm_num
  have hcount := realizedCount_forwardPath_one (2 : ℝ≥0) hr
  have hright := arrivalRightMax_forwardPath
    (U := squareRect 1 (by decide)) (θ := 0) (start := 0) (r := 2)
  have hleft := arrivalLeftOscillation_forwardPath
    (U := squareRect 1 (by decide)) (θ := 0) (start := 0) (r := 2)
  norm_num at hright hleft hcount
  exact ⟨hright, hleft, hcount⟩

end
end SquareIce.Probability.OriginalBackwardRightChannelObstructionClient
