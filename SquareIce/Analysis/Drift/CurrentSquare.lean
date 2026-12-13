import SquareIce.Analysis.Drift.CurrentMartingale
import SquareIce.Analysis.Martingale.StoppedSquare

/-! # Quenched compensated square on the observed walk filtration -/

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

theorem stronglyAdapted_qfbCurrentOccupation (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) :
    StronglyAdapted realTimeWalkFiltration
      (fun s : ℝ≥0 => qfbCurrentOccupation U Φ a start s) := by
  intro s
  let Y (j : ℕ) (z : QuenchedSpace) := Φ (tiledSkeletonState U a start z.2 j)
  let G (k : ℕ) (z : QuenchedSpace) :=
    (∑ j ∈ Finset.range k, z.1 j • Y j z) +
      ((s : ℝ) - ∑ j ∈ Finset.range k, z.1 j) • Y k z
  apply stronglyMeasurable_realTimeWalk_of_strata
    ((measurable_qfbCurrentOccupation Φ hΦ start s.coe_nonneg).comp
      (show Measurable (fun z : QuenchedSpace => (a,z)) from measurable_const.prodMk measurable_id))
    G
  · intro k
    rw [realTimeStratumPast_eq_completedJump]
    cases k with
    | zero =>
      simp only [G, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero]
      change StronglyMeasurable[completedJumpFiltration 0]
        (fun _ : QuenchedSpace => (s : ℝ) • Φ (jointTranslate U start a))
      exact stronglyMeasurable_const
    | succ k =>
      have hy (j : ℕ) (hj : j ≤ k + 1) :
          Measurable[completedJumpFiltration (k + 1)] (Y j) := by
        have h : StronglyMeasurable[Filtration.piLE k]
            (fun C => Φ (tiledSkeletonState U a start C j)) := by
          apply stronglyMeasurable_of_dependsOn_piLE
          intro C D hCD
          have hw := walkState_congr_of_choice_prefix start C D j
            (fun l hl => hCD l (Nat.le_of_lt_succ (hl.trans_le hj)))
          simp only [tiledSkeletonState]
          rw [hw]
        exact h.measurable.comp measurable_snd
      have hg (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
          Measurable[completedJumpFiltration (k + 1)] (fun z : QuenchedSpace => z.1 j) :=
        (measurable_eval_piLE k j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).comp measurable_fst
      apply Measurable.stronglyMeasurable
      exact (Finset.measurable_sum _ (fun j hj =>
        (hg j hj).smul (hy j (Finset.mem_range.mp hj).le))).add
          ((measurable_const.sub (Finset.measurable_sum _ hg)).smul (hy _ le_rfl))
  · intro k z hz
    have hcount : (realizedJumpClock z.1).count (s : ℝ) = k := by
      rw [realizedJumpClock_of_good z.1 hz.2]
      exact goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1
    have hh (j) : (realizedJumpClock z.1).holdingTime j = z.1 j := by
      rw [realizedJumpClock_of_good z.1 hz.2]
      exact goodJumpClock_holdingTime_eq_quenchedGap z hz.2 j
    change qfbCurrentOccupation U Φ a start s z = G k z
    rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z s.coe_nonneg, hcount,
      jumpClock_holdingStart_eq_sum_holdingTime]
    simp_rw [hh]
    rfl

include hB in
theorem martingale_qfbForwardResidual_sq_sub (hV : ∀ i, Measurable (V i)) :
    Martingale (fun (s : ℝ≥0) z => qfbForwardResidual U V a start s z ^ 2 -
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start s z)
      realTimeWalkFiltration (independentQuenchedLaw a.1 start) := by
  refine martingale_realTimeWalk_of_projection (qfbRawCompensatedSquare V a start) ?_ ?_ ?_
    (integrable_qfbStoppedSquare V hB a start)
    (qfbStoppedSquare_eq_condExp_terminal V hB a start)
    (fun _ ht => integrable_qfbForwardResidual_sq_sub V hB a start ht)
    (fun _ ht => condExp_qfbStoppedSquare_sub V hB a start ht)
  · funext z
    simp [qfbRawCompensatedSquare, qfbCompensatedSquare, qfbRawCompletedProcess,
      qfbCumulativeBracket, qfbHoldingBracketDefectProcess]
  · funext z
    simp [qfbForwardResidual_zero, qfbCurrentOccupation]
  · intro s
    exact ((stronglyAdapted_qfbForwardResidual V a start hV s).pow 2).sub
      (stronglyAdapted_qfbCurrentOccupation a start _ (measurable_qfbForwardBracketDensity V hV) s)

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
