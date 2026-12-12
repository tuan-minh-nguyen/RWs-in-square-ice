import SquareIce.Probability.TiledCorrectorForwardResidualOccupation
import SquareIce.Probability.CompletedArrivalTwoTime

/-! # Projection of the stopped compensated square

At completed arrivals we subtract the bracket with the actual holding
times. We project the value at the first arrival after a deterministic
time onto each completed prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory
open SquareIce.CellGrid
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

variable {U : Rect} (V : Axis → Environment × GridOffset U → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U) (start : Lattice)

/-- The square of the compensated sum less the bracket integrated
over the first $n$ holding times. -/
def qfbRawCompensatedSquare (n : ℕ) (z : QuenchedSpace) : ℝ :=
  qfbCompensatedSquare V a start n z - qfbHoldingBracketDefectProcess V a start n z

include hB

theorem integrable_qfbStoppedSquare (t : ℝ≥0) :
    Integrable (stoppedValue (qfbRawCompensatedSquare V a start)
      (firstArrivalAfter (t : ℝ))) (independentQuenchedLaw a.1 start) := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact (integrable_qfbTerminalCompensatedSquare V hB a start
    (isStoppingTime_firstArrivalAfter t.coe_nonneg) (firstArrivalAfter_ne_top_ae a.1 start t)
    (summable_tail_firstArrivalAfter a.1 start t)).sub
      (integrable_qfbHoldingBracketDefectProcess_firstArrivalAfter V hB a start t)

private theorem qfbStoppedHolding_eq_condExp_terminal (t : ℝ≥0) (n : ℕ) :
    let P := dynkinQuenchedClockSkeletonLaw a.1 start
    let τ := firstArrivalAfter (t : ℝ)
    let H := qfbHoldingBracketDefectProcess V a start
    stoppedProcess H τ n =ᵐ[P] P[stoppedValue H τ | completedJumpFiltration n] := by
  intro P τ H
  have hm : Martingale H completedJumpFiltration P :=
    martingale_qfbHoldingBracketDefectProcess V hB a start
  have hτ := isStoppingTime_firstArrivalAfter t.coe_nonneg
  have hf := firstArrivalAfter_ne_top_ae a.1 start t
  have ht := summable_tail_firstArrivalAfter a.1 start t
  have hC := qfbHoldingBracketDefectL1Bound_nonneg V B a start
  have hcond := setIntegral_norm_qfbHoldingBracketDefectProcess_step_le V hB a start
  have hs := ae_summable_norm_stoppedIncrement hm hτ hC hcond ht
  have hvar := integrable_stoppedAbsVariation hm hτ hC hcond ht
  have hstop := OptionalL2.martingale_stoppedProcess_real hm hτ
  apply hstop.eq_condExp_of_tendsto_eLpNorm
    (integrable_qfbHoldingBracketDefectProcess_firstArrivalAfter V hB a start t) _ n
  simp only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply, ← ofReal_norm]
  refine tendsto_lintegral_norm_of_dominated_convergence
    (fun j => (hstop.integrable j).aestronglyMeasurable) hvar.2 ?_ ?_
  · intro j
    filter_upwards [hf, hs] with z hz hz'
    rw [stoppedProcess, min_comm]
    exact norm_stoppedValue_min_const_le_stoppedAbsVariation (f := H) hz hz' j
  · filter_upwards [hf] with z hz
    simp_rw [stoppedProcess, min_comm (_ : WithTop ℕ) (firstArrivalAfter (t : ℝ) z)]
    exact tendsto_stoppedValue_min_const (f := H) hz

/-- We project separately the compensated square and the martingale
of centered holding times. -/
theorem qfbStoppedSquare_eq_condExp_terminal (t : ℝ≥0) (n : ℕ) :
    let P := independentQuenchedLaw a.1 start
    let τ := firstArrivalAfter (t : ℝ)
    let f := qfbRawCompensatedSquare V a start
    stoppedProcess f τ n =ᵐ[P] P[stoppedValue f τ | completedJumpFiltration n] := by
  rw [independentQuenchedLaw_eq_dynkin]
  intro P τ f
  have hτ := isStoppingTime_firstArrivalAfter t.coe_nonneg
  have hf := firstArrivalAfter_ne_top_ae a.1 start t
  have ht := summable_tail_firstArrivalAfter a.1 start t
  have hm : Martingale (qfbStoppedCompensatedSquare V a start τ) completedJumpFiltration P :=
    OptionalL2.martingale_stoppedProcess_real (martingale_qfbCompensatedSquare V hB a start) hτ
  have hui := uniformIntegrable_qfbStoppedCompensatedSquare V hB a start hτ hf ht
  have hi := integrable_qfbTerminalCompensatedSquare V hB a start hτ hf ht
  have hlim := ae_tendsto_qfbStoppedCompensatedSquare V a start hf
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.1
    (memLp_one_iff_integrable.mpr hi) hui.2.1 hlim
  have hx := hm.eq_condExp_of_tendsto_eLpNorm hi hLp n
  have hy := qfbStoppedHolding_eq_condExp_terminal V hB a start t n
  exact (hx.sub hy).trans (condExp_sub hi
    (integrable_qfbHoldingBracketDefectProcess_firstArrivalAfter V hB a start t)
    (completedJumpFiltration n)).symm

omit hB in
private theorem qfbForwardResidual_sq_sub_ae (t : ℝ≥0) :
    (fun z => qfbForwardResidual U V a start t z ^ 2 -
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start t z)
      =ᵐ[independentQuenchedLaw a.1 start]
        stoppedValue (qfbRawCompensatedSquare V a start) (firstArrivalAfter t) +
          qfbRealizedSecondMomentDefect V a start t := by
  filter_upwards [qfbForwardResidual_sq_ae_eq_stopped_add_defect_sub_overshoot V a start t,
    qfbCurrentOccupation_ae_eq_stoppedBracket_add_defect_sub_overshoot V a start t]
    with z hm hq
  rw [hm, hq, Pi.add_apply]
  unfold stoppedValue qfbRawCompensatedSquare qfbCompensatedSquare
  ring

theorem integrable_qfbForwardResidual_sq_sub {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun z => qfbForwardResidual U V a start t z ^ 2 -
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start t z)
      (independentQuenchedLaw a.1 start) :=
  ((integrable_qfbStoppedSquare V hB a start t).add
    (integrable_qfbRealizedSecondMomentDefect V hB a start ht)).congr
      (qfbForwardResidual_sq_sub_ae V a start t).symm

/-- On each event of $k$ completed jumps by $t$, we condition on the
completed observations. The remaining second moment defect has mean zero. -/
theorem condExp_qfbStoppedSquare_sub {t : ℝ≥0} (ht : 0 < t) (k : ℕ) :
    let Q := (independentQuenchedLaw a.1 start)[|quenchedStraddle (t : ℝ) k]
    let X := fun z => qfbForwardResidual U V a start t z ^ 2 -
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start t z
    Q[stoppedValue (qfbRawCompensatedSquare V a start) (firstArrivalAfter t) - X |
      realTimeStratumPast k] =ᵐ[Q] 0 := by
  intro Q X
  let D := qfbStraddleSecondMomentDefect V a start (t : ℝ) k
  have h : stoppedValue (qfbRawCompensatedSquare V a start) (firstArrivalAfter t) - X
      =ᵐ[Q] -D := by
    filter_upwards [cond_absolutelyContinuous.ae_le (qfbForwardResidual_sq_sub_ae V a start t),
      cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched a.1 start),
      ae_cond_mem (measurableSet_quenchedStraddle (t : ℝ) k)] with z he hg hz
    change X z = _ at he
    rw [Pi.sub_apply, he, Pi.add_apply, sub_add_cancel_left, Pi.neg_apply]
    unfold qfbRealizedSecondMomentDefect
    rw [realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hz, hg⟩]
  refine (condExp_congr_ae h).trans ((condExp_neg D (realTimeStratumPast k)).trans ?_)
  simpa only [neg_zero] using (condExp_qfbStraddleSecondMomentDefect V hB a start ht k).neg

end
end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
