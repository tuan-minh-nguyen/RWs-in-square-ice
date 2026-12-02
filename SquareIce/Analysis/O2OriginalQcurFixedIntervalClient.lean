/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2OriginalQcurFixedInterval

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Literal tiled-current client of original fixed-interval `qcur`

The interval is the original real interval and the current is exactly the
`tiledQuenchedDivergenceCurrentIntegral` used by `hcur`.  The common current
bound is constructed from the fixed-bond estimates.  Only the original
backward interval maximal estimate remains as a premise; the adjoint estimate
is not used in its place.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2OriginalQcurFixedIntervalClient

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ForwardRealIntervalMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Analysis.O2OriginalQcurFixedInterval

/-- The general original divergence-current interval maximum is literally the
squared real-time supremum of the square-ice tiled divergence current. -/
theorem qfbOriginalDivergenceCurrentIntervalMaxSqENN_tiled
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (z : QuenchedSpace) :
    qfbOriginalDivergenceCurrentIntervalMaxSqENN
      (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z =
    ⨆ t ≤ T, ENNReal.ofReal
      ‖tiledQuenchedDivergenceCurrentIntegral G U ν hν P a start (t : ℝ) z‖ ^ 2 := by
  unfold qfbOriginalDivergenceCurrentIntervalMaxSqENN
    tiledQuenchedDivergenceCurrentIntegral qfbCurrentOccupation
  simp only [qfbCurrentDivergence_tiledArrowWeightedOriginCurrent]

/-- Literal tiled-current fixed-interval `qcur` assembly.  The choice of `B`
and its uniform current bound are discharged by the existing fixed-bond
current estimate.  The displayed backward premise is on the **original**
Dynkin law, not on `qfbAdjointClockSkeletonLaw`. -/
theorem lintegral_tiledOriginalDivergenceCurrentIntervalMaxSqENN_le_of_originalBackward
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    let B := Classical.choose
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
    (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start
        (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) →
    (∫⁻ z, (⨆ t ≤ T, ENNReal.ofReal
        ‖tiledQuenchedDivergenceCurrentIntegral G U ν hν P a start (t : ℝ) z‖ ^ 2)
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * ENNReal.ofReal (
      8 * (∫ z, qfbTerminalBracket (tiledArrowWeightedOriginCurrent G U ν hν P)
        a start (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) +
    2 * ENNReal.ofReal (
      8 * (∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start
        (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) := by
  dsimp only
  intro hback
  have hmain := O2OriginalQcurFixedIntervalCompletedBracketL2
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P)
    (Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P))
    a start T hback
  simpa only [qfbOriginalDivergenceCurrentIntervalMaxSqENN_tiled] using hmain

end

end SquareIce.Analysis.O2OriginalQcurFixedIntervalClient
