/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardEndpointChannel

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Native square-ice client of the original backward endpoint reduction

The observable is the actual `tiledArrowWeightedOriginCurrent`.  Both finite
endpoint channels and every positive-count stratum remain explicit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardEndpointChannelClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardEndpointChannel

/-- Literal native physical-current instance of the exact positive-count
endpoint decomposition.  No bracket estimate, current bound, or unfinished-age
smallness is supplied by this client. -/
theorem lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_positive_le_arrivalEndpoints
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) +
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalRightMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) := by
  exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_arrivalEndpoints
    D U (tiledArrowWeightedOriginCurrent G U ν hν P)
      (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) start T

end

end SquareIce.Probability.OriginalBackwardEndpointChannelClient
