/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardStoppedRange

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Native tiled-current client of the coefficient-eight oscillation bound

The current bound is the actual fixed-bond estimate for the tiled arrow
current.  No new statistic or independent conditional law is introduced.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardStoppedRangeClient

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
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardStoppedRange

/-- Actual square-ice physical-current client of the positive-count
arrival-left oscillation bound.  This is not an absolute interval estimate:
the separate age-zero/right-channel anchor remains outside its conclusion. -/
theorem lintegral_tiledOriginalArrivalLeftOscillationSqENN_positive_le_eight
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) (T : ℝ≥0) :
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftOscillationSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (8 * ∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U := by
  let B := Classical.choose (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  have hB : ∀ i b, ‖tiledArrowWeightedOriginCurrent G U ν hν P i b‖ ≤ B := by
    simpa only [Real.norm_eq_abs, B] using Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  exact lintegral_originalArrivalLeftOscillationSqENN_positive_le_eight_stoppedBracket
    D U (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start T

end
end SquareIce.Probability.OriginalBackwardStoppedRangeClient
