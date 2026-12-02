/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Literal tiled-current client of the backward interval maximum

The bounded current is the actual `tiledArrowWeightedOriginCurrent`; its common
bound is obtained from the existing fixed-bond estimates rather than added as
a hypothesis. The bracket and unfinished drift remain explicit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximalClient

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

/-- Actual square-ice tiled-current interval maximal bound. The numerical
constant is the common bound already constructed for the two current
components; no new boundedness or measurability premise occurs. -/
theorem integrable_and_integral_tiledAdjointResidualIntervalMaxSq_le
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    let B := Classical.choose
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
    Integrable (qfbAdjointResidualIntervalMaxSq U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start T)
      (qfbAdjointClockSkeletonLaw U a start) ∧
    (∫ z, qfbAdjointResidualIntervalMaxSq U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
      8 * (∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) +
      2 * (4 * B * (T : ℝ)) ^ 2 := by
  dsimp only
  exact integrable_and_integral_qfbAdjointResidualIntervalMaxSq_le
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P)
    (Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)) a start T

end

end SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximalClient
