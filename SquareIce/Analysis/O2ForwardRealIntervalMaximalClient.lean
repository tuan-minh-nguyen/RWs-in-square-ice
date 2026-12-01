/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealIntervalMaximal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Literal tiled-current client of real-interval maximal control

The only data supplied here are the actual tiled arrow-weighted origin current
and its already established measurability/common bound.  The maximal square
ranges over every nonnegative real time at most `T`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2ForwardRealIntervalMaximalClient

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Analysis.O2ForwardRealIntervalMaximal

/-- Literal tiled-current integrable interval maximal square.  The first term
is the first-arrival completed bracket; the second retains the explicit
unfinished-drift bound.  There is no real-grid or path-regularity premise. -/
theorem integrable_and_integral_tiledForwardResidualIntervalMaxSq_le_explicit
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    ∃ B : ℝ,
      Integrable (qfbForwardResidualIntervalMaxSq
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start T)
        (dynkinQuenchedClockSkeletonLaw a.1 start) ∧
      (∫ z, qfbForwardResidualIntervalMaxSq
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact ⟨B, integrable_and_integral_qfbForwardResidualIntervalMaxSq_le _
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB a start T⟩

/-- The same client displayed directly as the real conditionally complete
supremum of all literal squared residual norms on `[0,T]`. -/
theorem integral_tiledForwardResidual_iSup_sq_le_explicit
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    ∃ B : ℝ,
      (∫ z, (⨆ t ≤ T, ‖qfbForwardResidual U
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start (t : ℝ) z‖ ^ 2)
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2 := by
  obtain ⟨B, _hInt, hbound⟩ :=
    integrable_and_integral_tiledForwardResidualIntervalMaxSq_le_explicit
      G U ν hν P a start T
  refine ⟨B, ?_⟩
  simpa only [qfbForwardResidualIntervalMaxSq_eq_iSup] using hbound

end

end SquareIce.Analysis.O2ForwardRealIntervalMaximalClient
