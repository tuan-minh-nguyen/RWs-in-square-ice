import SquareIce.Analysis.Martingale.RealTimeProjection
import SquareIce.Probability.TiledCorrectorForwardResidualOccupation

/-! # Quenched martingale for the compensated current in real time -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
open SquareIce.CellGrid SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

variable {U : Rect} (V : Axis → Environment × GridOffset U → ℝ) {B : ℝ}
  (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U) (start : Lattice)

theorem stronglyAdapted_qfbForwardResidual (hV : ∀ i, Measurable (V i)) :
    StronglyAdapted realTimeWalkFiltration
      (fun s : ℝ≥0 => qfbForwardResidual U V a start s) := by
  intro s
  apply stronglyMeasurable_realTimeWalk_of_strata
    ((measurable_qfbForwardResidual V hV start s.coe_nonneg).comp
      (show Measurable (fun z : QuenchedSpace => (a,z)) from measurable_const.prodMk measurable_id))
    (qfbStraddleBase V a start s) (stronglyMeasurable_qfbStraddleBase V a start s)
  exact fun _ z hz => qfbForwardResidual_eq_straddleBase V a start z hz.2 hz.1

theorem qfbForwardResidual_zero : qfbForwardResidual U V a start 0 = 0 := by
  funext z
  have h := (realizedJumpClock z.1).first_pos
  have hc := ((realizedJumpClock z.1).count_eq_zero_iff 0).mpr h
  simp [qfbForwardResidual, qfbSignedJumpSum, hc, qfbCurrentOccupation]

include hB in
theorem memLp_qfbForwardResidual (s : ℝ≥0) :
    MemLp (qfbForwardResidual U V a start s) 2 (independentQuenchedLaw a.1 start) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with hs | hs
  · rw [← hs, NNReal.coe_zero, qfbForwardResidual_zero]
    exact MemLp.zero
  apply ((memLp_qfbRawCompletedProcess_firstArrivalAfter_two V hB a start s).sub
    (memLp_qfbRealizedStraddleCorrection V hB a start hs)).ae_eq
  filter_upwards [ae_goodRateTwoGaps_quenched a.1 start] with z hg
  have hk := mem_quenchedStraddle_count z hg s.coe_nonneg
  rw [Pi.sub_apply, qfbRealizedStraddleCorrection_eq_of_mem V a start hg hk,
    qfbForwardResidual_eq_stopped_sub_straddleCorrection V a start z hg hk]

include hB in
theorem martingale_qfbForwardResidual (hV : ∀ i, Measurable (V i)) :
    Martingale (fun s : ℝ≥0 => qfbForwardResidual U V a start s)
      realTimeWalkFiltration (independentQuenchedLaw a.1 start) := by
  refine martingale_realTimeWalk_of_projection (qfbRawCompletedProcess V a start) rfl
    (qfbForwardResidual_zero V a start) (stronglyAdapted_qfbForwardResidual V a start hV)
    (fun s => (memLp_qfbRawCompletedProcess_firstArrivalAfter_two V hB a start s).integrable
      one_le_two) ?_ (fun s _ => (memLp_qfbForwardResidual V hB a start s).integrable
      one_le_two) ?_
  · intro s n
    exact qfbStoppedRawProcess_eq_condExp_terminal V hB a start
      (isStoppingTime_firstArrivalAfter s.coe_nonneg) (firstArrivalAfter_ne_top_ae a.1 start s)
      (summable_tail_firstArrivalAfter a.1 start s) n
  · intro s hs k
    refine EventuallyEq.trans (condExp_congr_ae ?_)
      (condExp_qfbStraddleCorrection_stratum V hB a start hs k)
    filter_upwards [cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched a.1 start),
      ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
    rw [Pi.sub_apply, qfbForwardResidual_eq_stopped_sub_straddleCorrection V a start z hg hz,
      sub_sub_cancel]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
