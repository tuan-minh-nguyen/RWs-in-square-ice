/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealTimeGridMaximal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Literal tiled-current client of real-grid maximal control

The finite real-time grid is arbitrary apart from nonemptiness and its common
horizon.  The current is the actual tiled arrow-weighted origin current.  Its
measurability and common bound are supplied by the accepted tiled-current
lemmas, so those two assumptions disappear from the client statement.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal

/-- Literal tiled-current real-grid maximal estimate.  The first term is the
first-arrival completed bracket; the second retains every unfinished holding
drift through the explicit `4*B*T` bound on its grid maximum. -/
theorem integral_tiledForwardResidualGridMax_sq_le_explicit
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    ∃ B : ℝ,
      (∫ z, (qfbForwardResidualGridMax
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start s hs z) ^ 2
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  refine ⟨B, integral_qfbForwardResidualGridMax_sq_le_explicit _
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB a start hs hsT⟩

/-- A nonempty two-time real grid is a legitimate client of the theorem, not a
count-skeleton grid: arbitrary nonnegative real times `r,t` bounded by `T`
are inserted literally. -/
theorem integral_tiledForwardResidual_twoTimeGrid_sq_le_explicit
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice)
    (r t T : ℝ≥0) (hr : r ≤ T) (ht : t ≤ T) :
    ∃ B : ℝ,
      (∫ z, (qfbForwardResidualGridMax
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start {r, t}
          (Finset.insert_nonempty r {t}) z) ^ 2
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket
          (tiledArrowWeightedOriginCurrent G U ν hν P) a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2 := by
  apply integral_tiledForwardResidualGridMax_sq_le_explicit G U ν hν P a start
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact hr
  · exact ht

end

end SquareIce.Analysis.O2ForwardRealTimeGridMaximalClient
