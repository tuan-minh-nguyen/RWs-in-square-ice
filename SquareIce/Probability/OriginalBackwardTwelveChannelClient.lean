/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardTwelveChannel

set_option autoImplicit false

/-! Native square-ice consumer of the sharper exact-count backward bound. -/

open MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.Probability.OriginalBackwardTwelveChannelClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardExactPositiveMass

/-- Actual square-ice tiled-current client of the coefficient-twelve exact
mass bound.  The common current bound is the native fixed-bond witness. -/
theorem lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_le_exactCountMass_twelve
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q, qfbOriginalBackwardResidualIntervalMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    12 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    ENNReal.ofReal ((4 - 3 * Real.exp (-(2 * (T : ℝ)))) *
      (4 * Classical.choose
        (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P) *
        (T : ℝ)) ^ 2) := by
  let B := Classical.choose
    (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  have hB : ∀ i b, ‖tiledArrowWeightedOriginCurrent G U ν hν P i b‖ ≤ B := by
    simpa only [Real.norm_eq_abs, B] using Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  exact lintegral_originalBackwardResidualIntervalMaxSqENN_le_exactCountMass_twelve
    D U (tiledArrowWeightedOriginCurrent G U ν hν P)
      (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start T

end

end SquareIce.Probability.OriginalBackwardTwelveChannelClient
