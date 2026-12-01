/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardResidualEnergy
import SquareIce.Probability.TiledCorrectorForwardBackwardCurrentHcur

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Literal square-ice client of the backward energy estimate

The datum is the actual coordinate used in `hcur`.  The residual is the
literal backward residual on the original augmented quenched law; its current
is `tiledArrowWeightedOriginCurrent`, not a surrogate or reversed test process.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2BackwardResidualEnergy

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Actual coordinate-datum backward residual estimate.  Stationarity converts
the unweighted current second moment to the fourth cell moment; the explicit
`50` cell bound therefore gives the displayed constant `100`. -/
theorem integral_qfbBackwardResidual_sq_coordinateDatum_le_hundred
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hsMass : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      100 * T * Rect.area U * s ^ 8 := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν
    (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  obtain ⟨E, _hf, hEb⟩ := exists_qfbBracketDensity_tiled_bound G U ν hν
    (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
  have hEr : ∀ a, ‖qfbBackwardBracketDensity U
      (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) a‖ ≤ E := by
    intro a
    simpa only [Complex.norm_real] using hEb a
  have hbase := integral_qfbBackwardResidual_sq_le_two_mul_time_energy D U
    (tiledArrowWeightedOriginCurrent G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν
      (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
    hB hEr start hT
  rw [integral_qfbCurrentSquaredNorm_coordinateDatum] at hbase
  have hcell := coordinateFourthCellMoment_le_fifty_of_inv_le D G U ν hν i s C
    hC hsMass hsC
  calc
    _ ≤ 2 * T * coordinateFourthCellMoment D G U ν hν i
        (s • EuclideanSpace.single i (1 : ℝ)) := hbase
    _ ≤ 2 * T * (50 * Rect.area U * s ^ 8) :=
      mul_le_mul_of_nonneg_left hcell (mul_nonneg (by norm_num) hT)
    _ = 100 * T * Rect.area U * s ^ 8 := by ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2BackwardResidualEnergy
