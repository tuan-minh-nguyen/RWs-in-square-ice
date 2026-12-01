/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualBracketMaximal
import SquareIce.Probability.TiledCorrectorForwardBackwardResidualIntegrability

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Finite real-time maxima of the forward qfb residual

The real-time residual is decomposed into its completed-arrival martingale and
its literal unfinished holding drift.  Stopped Doob bounds and monotone
convergence over count caps yield a finite-real-grid maximal second-moment
comparison.  The unfinished drift appears as its own nonnegative grid-maximal
second moment; it is not replaced by a completed-arrival term or discarded.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2ForwardRealTimeGridMaximal

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal

/-- The literal unfinished holding drift in the accepted completed/unfinished
real-time decomposition.  Its sign is the sign subtracted from the raw process. -/
def qfbForwardUnfinishedDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  ((t : ℝ) - (realizedJumpClock z.1).holdingStart
      ((realizedJumpClock z.1).count (t : ℝ))) *
    qfbForwardCompensator U V (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count (t : ℝ)))

/-- Exact literal residual/completed/unfinished identity on every good path. -/
theorem qfbForwardResidual_eq_raw_sub_unfinishedDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    qfbForwardResidual U V a start (t : ℝ) z =
      qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z -
        qfbForwardUnfinishedDrift V a start t z := by
  exact qfbForwardResidual_eq_rawCompletedProcess_sub_unfinished
    V a start t.coe_nonneg z hg

/-- The maximum residual norm on an arbitrary nonempty finite real-time grid. -/
def qfbForwardResidualGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (s : Finset ℝ≥0) (hs : s.Nonempty) (z : QuenchedSpace) : ℝ :=
  (s.sup' hs fun t => fun z => ‖qfbForwardResidual U V a start (t : ℝ) z‖) z

/-- The maximum norm of the literal unfinished drift on the same time grid. -/
def qfbForwardUnfinishedGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (s : Finset ℝ≥0) (hs : s.Nonempty) (z : QuenchedSpace) : ℝ :=
  (s.sup' hs fun t => fun z => ‖qfbForwardUnfinishedDrift V a start t z‖) z

/-- The residual grid maximum restricted to the event that the terminal count
is at most `N`.  The restriction is used only for the stopping-time estimate. -/
def qfbForwardCountCappedGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (s : Finset ℝ≥0) (hs : s.Nonempty) (T : ℝ≥0) (N : ℕ)
    (z : QuenchedSpace) : ℝ :=
  if ClockBridge.realizedCount z.1 T ≤ N then
    qfbForwardResidualGridMax V a start s hs z else 0

lemma qfbForwardResidualGridMax_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (z : QuenchedSpace) :
    0 ≤ qfbForwardResidualGridMax V a start s hs z := by
  let t := Classical.choose hs
  have ht : t ∈ s := Classical.choose_spec hs
  unfold qfbForwardResidualGridMax
  rw [Finset.sup'_apply]
  exact (norm_nonneg (qfbForwardResidual U V a start (t : ℝ) z)).trans
    (Finset.le_sup' (fun u : ℝ≥0 => ‖qfbForwardResidual U V a start (u : ℝ) z‖) ht)

lemma qfbForwardUnfinishedGridMax_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (z : QuenchedSpace) :
    0 ≤ qfbForwardUnfinishedGridMax V a start s hs z := by
  let t := Classical.choose hs
  have ht : t ∈ s := Classical.choose_spec hs
  unfold qfbForwardUnfinishedGridMax
  rw [Finset.sup'_apply]
  exact (norm_nonneg (qfbForwardUnfinishedDrift V a start t z)).trans
    (Finset.le_sup' (fun u : ℝ≥0 => ‖qfbForwardUnfinishedDrift V a start u z‖) ht)

lemma qfbForwardCountCappedGridMax_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (T : ℝ≥0) (N : ℕ) (z : QuenchedSpace) :
    0 ≤ qfbForwardCountCappedGridMax V a start s hs T N z := by
  unfold qfbForwardCountCappedGridMax
  split_ifs
  · exact qfbForwardResidualGridMax_nonneg V a start hs z
  · exact le_rfl

/-- On a good path, the actual count identifies the first-arrival stopping time
used to control every completed prefix up to the terminal horizon. -/
theorem firstArrivalAfter_eq_realizedCount_add_one
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (T : ℝ≥0) :
    firstArrivalAfter (T : ℝ) z =
      ((ClockBridge.realizedCount z.1 T + 1 : ℕ) : WithTop ℕ) := by
  have hk := mem_quenchedStraddle_count z hg T.coe_nonneg
  rw [firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
  congr 2
  rw [ClockBridge.realizedCount, realizedJumpClock_of_good z.1 hg]

/-- A completed value at an earlier real time is bounded by the running maximum
of the actual stopped process at the terminal first-arrival time. -/
theorem norm_raw_le_partialSups_stopped {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {t T : ℝ≥0} (htT : t ≤ T) {N : ℕ}
    (hcap : ClockBridge.realizedCount z.1 T ≤ N) :
    ‖qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z‖ ≤
      partialSups (fun k z => ‖qfbStoppedRawProcess V a start
        (firstArrivalAfter (T : ℝ)) k z‖) N z := by
  let τ := firstArrivalAfter (T : ℝ)
  have hcount : ClockBridge.realizedCount z.1 t ≤ N :=
    (ClockBridge.monotone_realizedCount z.1 htT).trans hcap
  have hkτ : (ClockBridge.realizedCount z.1 t : WithTop ℕ) ≤ τ z := by
    rw [show τ z = firstArrivalAfter (T : ℝ) z from rfl,
      firstArrivalAfter_eq_realizedCount_add_one z hg T]
    exact_mod_cast (Nat.le_succ_of_le
      (ClockBridge.monotone_realizedCount z.1 htT))
  have hstop : qfbStoppedRawProcess V a start τ
      (ClockBridge.realizedCount z.1 t) z =
      qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z := by
    exact stoppedProcess_eq_of_le hkτ
  calc
    _ = ‖qfbStoppedRawProcess V a start τ
        (ClockBridge.realizedCount z.1 t) z‖ := by rw [hstop]
    _ ≤ _ := le_partialSups_of_le
      (fun k (w : QuenchedSpace) => ‖qfbStoppedRawProcess V a start τ k w‖) hcount z

/-- Exact pathwise comparison of the capped residual grid maximum with the
stopped completed-arrival maximum and the separate unfinished grid maximum. -/
theorem qfbForwardCountCappedGridMax_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (N : ℕ)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    qfbForwardCountCappedGridMax V a start s hs T N z ≤
      partialSups (fun k z => ‖qfbStoppedRawProcess V a start
          (firstArrivalAfter (T : ℝ)) k z‖) N z +
        qfbForwardUnfinishedGridMax V a start s hs z := by
  have hR : 0 ≤ partialSups (fun k z => ‖qfbStoppedRawProcess V a start
      (firstArrivalAfter (T : ℝ)) k z‖) N z :=
    (norm_nonneg (qfbStoppedRawProcess V a start (firstArrivalAfter (T : ℝ)) 0 z)).trans
      (le_partialSups_of_le (fun k (w : QuenchedSpace) =>
        ‖qfbStoppedRawProcess V a start (firstArrivalAfter (T : ℝ)) k w‖)
        (Nat.zero_le N) z)
  have hU := qfbForwardUnfinishedGridMax_nonneg V a start hs z
  unfold qfbForwardCountCappedGridMax
  split_ifs with hcap
  · unfold qfbForwardResidualGridMax
    rw [Finset.sup'_apply]
    apply Finset.sup'_le
    intro t ht
    calc
      ‖qfbForwardResidual U V a start (t : ℝ) z‖ =
          ‖qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z -
            qfbForwardUnfinishedDrift V a start t z‖ := by
              rw [qfbForwardResidual_eq_raw_sub_unfinishedDrift V a start t z hg]
      _ ≤ ‖qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z‖ +
          ‖qfbForwardUnfinishedDrift V a start t z‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add
        (norm_raw_le_partialSups_stopped V a start z hg (hsT t ht) hcap)
        (by
          change _ ≤ (s.sup' hs fun t => fun z =>
            ‖qfbForwardUnfinishedDrift V a start t z‖) z
          rw [Finset.sup'_apply]
          exact Finset.le_sup'
            (fun u : ℝ≥0 => ‖qfbForwardUnfinishedDrift V a start u z‖) ht)
  · positivity

/-- Capped maximum squared, with the explicit factor two accounting for the
completed and unfinished terms rather than cancelling their cross moment. -/
theorem qfbForwardCountCappedGridMax_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (N : ℕ)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    (qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2 ≤
      2 * (partialSups (fun k z => ‖qfbStoppedRawProcess V a start
          (firstArrivalAfter (T : ℝ)) k z‖) N z) ^ 2 +
        2 * (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 := by
  have h := qfbForwardCountCappedGridMax_le V a start hs hsT N z hg
  have hR : 0 ≤ partialSups (fun k z => ‖qfbStoppedRawProcess V a start
      (firstArrivalAfter (T : ℝ)) k z‖) N z :=
    (norm_nonneg (qfbStoppedRawProcess V a start (firstArrivalAfter (T : ℝ)) 0 z)).trans
      (le_partialSups_of_le (fun k (w : QuenchedSpace) =>
        ‖qfbStoppedRawProcess V a start (firstArrivalAfter (T : ℝ)) k w‖)
        (Nat.zero_le N) z)
  have hU := qfbForwardUnfinishedGridMax_nonneg V a start hs z
  have hF := qfbForwardCountCappedGridMax_nonneg V a start hs T N z
  calc
    _ ≤ (partialSups (fun k z => ‖qfbStoppedRawProcess V a start
          (firstArrivalAfter (T : ℝ)) k z‖) N z +
        qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 :=
      pow_le_pow_left₀ hF h 2
    _ ≤ _ := by nlinarith [sq_nonneg (partialSups (fun k z =>
        ‖qfbStoppedRawProcess V a start (firstArrivalAfter (T : ℝ)) k z‖) N z -
        qfbForwardUnfinishedGridMax V a start s hs z)]

/-- Evaluation of the completed process at the actual count is measurable. -/
lemma measurable_raw_at_realizedCount {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0) :
    Measurable (fun z : QuenchedSpace => qfbRawCompletedProcess V a start
      (ClockBridge.realizedCount z.1 t) z) := by
  apply measurable_nat_dependent_eval
  · exact (SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.measurable_realizedCount t).comp
      measurable_fst
  · intro k
    exact ((adapted_qfbRawCompletedProcess V a start k).mono
      (completedJumpFiltration.le k)).measurable

/-- The unfinished drift is almost-everywhere measurable: on the good fibres
used by the established path identity it is the measurable completed value
minus the measurable literal residual. -/
lemma aeStronglyMeasurable_qfbForwardUnfinishedDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0) :
    AEStronglyMeasurable (qfbForwardUnfinishedDrift V a start t)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hraw := measurable_raw_at_realizedCount V a start t
  have hres : Measurable (fun z : QuenchedSpace =>
      qfbForwardResidual U V a start (t : ℝ) z) :=
    (measurable_qfbForwardResidual V hV start t.coe_nonneg).comp
      (measurable_const.prodMk measurable_id)
  have heq : (fun z : QuenchedSpace =>
      qfbRawCompletedProcess V a start (ClockBridge.realizedCount z.1 t) z -
        qfbForwardResidual U V a start (t : ℝ) z) =ᵐ[P]
      qfbForwardUnfinishedDrift V a start t := by
    filter_upwards [ae_goodRateTwoGaps_dynkin a.1 start] with z hg
    rw [qfbForwardResidual_eq_raw_sub_unfinishedDrift V a start t z hg]
    ring
  exact (hraw.sub hres).aestronglyMeasurable.congr heq

/-- Measurability of the finite unfinished-grid maximum. -/
lemma aeStronglyMeasurable_qfbForwardUnfinishedGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) :
    AEStronglyMeasurable (qfbForwardUnfinishedGridMax V a start s hs)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  apply AEMeasurable.aestronglyMeasurable
  unfold qfbForwardUnfinishedGridMax
  change AEMeasurable (s.sup' hs (fun t => fun z =>
    ‖qfbForwardUnfinishedDrift V a start t z‖)) _
  exact Finset.sup'_induction hs (fun t => fun z =>
      ‖qfbForwardUnfinishedDrift V a start t z‖)
    (p := fun g => AEMeasurable g (dynkinQuenchedClockSkeletonLaw a.1 start))
    (fun _ hf _ hg => hf.sup hg) (fun t _ht =>
      (aeStronglyMeasurable_qfbForwardUnfinishedDrift V hV a start t).aemeasurable.norm)

/-- Exact measurability of the finite residual-grid maximum. -/
lemma measurable_qfbForwardResidualGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) :
    Measurable (qfbForwardResidualGridMax V a start s hs) := by
  unfold qfbForwardResidualGridMax
  apply Finset.measurable_sup'
  intro t _ht
  exact ((measurable_qfbForwardResidual V hV start t.coe_nonneg).comp
    (measurable_const.prodMk measurable_id)).norm

/-- Exact measurability of every count-capped residual-grid maximum. -/
lemma measurable_qfbForwardCountCappedGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (T : ℝ≥0) (N : ℕ) :
    Measurable (qfbForwardCountCappedGridMax V a start s hs T N) := by
  unfold qfbForwardCountCappedGridMax
  apply Measurable.ite
  · exact measurableSet_le
      ((SquareIce.FullPlaneWalk.ContinuousNaturalFiltration.measurable_realizedCount T).comp
        measurable_fst) measurable_const
  · exact measurable_qfbForwardResidualGridMax V hV a start hs
  · exact measurable_const

/-- The deterministic elapsed-time/current bound controls every unfinished
value on a grid contained in `[0,T]`. -/
theorem qfbForwardUnfinishedGridMax_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (z : QuenchedSpace) :
    qfbForwardUnfinishedGridMax V a start s hs z ≤ 4 * B * (T : ℝ) := by
  have hB0 : 0 ≤ 4 * B :=
    (norm_nonneg (qfbForwardCompensator U V (jointTranslate U start a))).trans
      (norm_qfbForwardCompensator_le V hB _)
  unfold qfbForwardUnfinishedGridMax
  rw [Finset.sup'_apply]
  apply Finset.sup'_le
  intro t ht
  have hcomp := norm_qfbForwardCompensator_le V hB
    (tiledSkeletonState U a start z.2 ((realizedJumpClock z.1).count (t : ℝ)))
  have hAge := abs_unfinishedElapsed_le (realizedJumpClock z.1) t.coe_nonneg
  change ‖((t : ℝ) - (realizedJumpClock z.1).holdingStart
      ((realizedJumpClock z.1).count (t : ℝ))) *
    qfbForwardCompensator U V (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count (t : ℝ)))‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ (t : ℝ) * (4 * B) :=
      mul_le_mul hAge hcomp (norm_nonneg _) t.coe_nonneg
    _ ≤ (T : ℝ) * (4 * B) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsT t ht) hB0
    _ = 4 * B * (T : ℝ) := by ring

lemma integrable_qfbForwardUnfinishedGridMax_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    Integrable (fun z => (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  apply Integrable.of_bound
    ((aeStronglyMeasurable_qfbForwardUnfinishedGridMax V hV a start hs).pow 2)
    ((4 * B * (T : ℝ)) ^ 2)
  filter_upwards with z
  change ‖(qfbForwardUnfinishedGridMax V a start s hs z) ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (qfbForwardUnfinishedGridMax_nonneg V a start hs z)
    (qfbForwardUnfinishedGridMax_le V hB a start hs hsT z) 2

/-- **Count-capped finite-real-grid maximal comparison.**  The right side is
uniform in the cap: it uses the actual integrable first-arrival terminal
bracket and the literal unfinished-grid second moment. -/
theorem integral_qfbForwardCountCappedGridMax_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (N : ℕ) :
    (∫ z, (qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let τ := firstArrivalAfter (T : ℝ)
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  have hfin : ∀ᵐ z ∂P, τ z ≠ ⊤ := firstArrivalAfter_ne_top_ae a.1 start T
  let R : ℕ → QuenchedSpace → ℝ := fun k z =>
    ‖qfbStoppedRawProcess V a start τ k z‖
  have hR2 (k : ℕ) : MemLp (R k) 2 P :=
    (memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) k).norm
  have hmax2 : MemLp (partialSups R N) 2 P := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 P)
      (fun _ ha _ hb => ha.sup hb) (fun k _hk => hR2 k)
  have hRi : Integrable (fun z => (partialSups R N z) ^ 2) P := hmax2.integrable_sq
  have hUi := integrable_qfbForwardUnfinishedGridMax_sq V hV hB a start hs hsT
  have hdom : Integrable (fun z => 2 * (partialSups R N z) ^ 2 +
      2 * (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2) P :=
    (hRi.const_mul 2).add (hUi.const_mul 2)
  have hpoint : (fun z => (qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2) ≤ᵐ[P]
      fun z => 2 * (partialSups R N z) ^ 2 +
        2 * (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 := by
    filter_upwards [ae_goodRateTwoGaps_dynkin a.1 start] with z hg
    exact qfbForwardCountCappedGridMax_sq_le V a start hs hsT N z hg
  have hFi : Integrable (fun z =>
      (qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2) P := by
    apply hdom.mono'
      ((measurable_qfbForwardCountCappedGridMax V hV a start hs T N).pow_const 2
        |>.aestronglyMeasurable)
    filter_upwards [hpoint] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  have hdoob : (∫ z, (partialSups R N z) ^ 2 ∂P) ≤
      4 * ∫ z, qfbStoppedBracket V a start τ N z ∂P := by
    exact integral_sq_partialSups_qfbStoppedRawProcess_le_four_stoppedBracket
      V hB a start hτ N
  have hbr : (∫ z, qfbStoppedBracket V a start τ N z ∂P) ≤
      ∫ z, qfbTerminalBracket V a start τ z ∂P := by
    apply integral_mono_ae (integrable_qfbStoppedBracket V hB a start hτ N)
      (integrable_qfbBracket_firstArrivalAfter V hB a start T)
    filter_upwards [ae_qfbStoppedBracket_le_terminal V a start hfin] with z hz
    exact hz N
  calc
    _ ≤ ∫ z, (2 * (partialSups R N z) ^ 2 +
        2 * (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2) ∂P :=
      integral_mono_ae hFi hdom hpoint
    _ = 2 * (∫ z, (partialSups R N z) ^ 2 ∂P) +
        2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 ∂P) := by
      rw [integral_add (hRi.const_mul 2) (hUi.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      nlinarith

/-- Count caps form a monotone family of nonnegative residual maxima. -/
theorem monotone_qfbForwardCountCappedGridMax {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (T : ℝ≥0) :
    Monotone (fun N => qfbForwardCountCappedGridMax V a start s hs T N) := by
  intro N M hNM z
  have hnonneg := qfbForwardResidualGridMax_nonneg V a start hs z
  unfold qfbForwardCountCappedGridMax
  by_cases hN : ClockBridge.realizedCount z.1 T ≤ N
  · have hM : ClockBridge.realizedCount z.1 T ≤ M := hN.trans hNM
    simp only [if_pos hN, if_pos hM]
    exact le_rfl
  · simp only [if_neg hN]
    split_ifs
    · exact hnonneg
    · exact le_rfl

/-- The countable supremum of the capped squares is exactly the uncapped
finite-real-grid maximal square, path by path. -/
theorem iSup_qfbForwardCountCappedGridMax_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) (T : ℝ≥0) (z : QuenchedSpace) :
    (⨆ N, ENNReal.ofReal
      ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2)) =
      ENNReal.ofReal ((qfbForwardResidualGridMax V a start s hs z) ^ 2) := by
  apply le_antisymm
  · apply iSup_le
    intro N
    apply ENNReal.ofReal_le_ofReal
    have hle : qfbForwardCountCappedGridMax V a start s hs T N z ≤
        qfbForwardResidualGridMax V a start s hs z := by
      unfold qfbForwardCountCappedGridMax
      split_ifs
      · exact le_rfl
      · exact qfbForwardResidualGridMax_nonneg V a start hs z
    exact pow_le_pow_left₀
      (qfbForwardCountCappedGridMax_nonneg V a start hs T N z) hle 2
  · apply le_iSup_of_le (ClockBridge.realizedCount z.1 T)
    simp [qfbForwardCountCappedGridMax]

lemma integrable_qfbForwardCountCappedGridMax_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) (N : ℕ) :
    Integrable (fun z => (qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let τ := firstArrivalAfter (T : ℝ)
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  let R : ℕ → QuenchedSpace → ℝ := fun k z =>
    ‖qfbStoppedRawProcess V a start τ k z‖
  have hR2 (k : ℕ) : MemLp (R k) 2 P :=
    (memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) k).norm
  have hmax2 : MemLp (partialSups R N) 2 P := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 P)
      (fun _ ha _ hb => ha.sup hb) (fun k _hk => hR2 k)
  have hRi := hmax2.integrable_sq
  have hUi := integrable_qfbForwardUnfinishedGridMax_sq V hV hB a start hs hsT
  have hdom : Integrable (fun z => 2 * (partialSups R N z) ^ 2 +
      2 * (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2) P :=
    (hRi.const_mul 2).add (hUi.const_mul 2)
  apply hdom.mono'
    ((measurable_qfbForwardCountCappedGridMax V hV a start hs T N).pow_const 2
      |>.aestronglyMeasurable)
  filter_upwards [ae_goodRateTwoGaps_dynkin a.1 start] with z hg
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact qfbForwardCountCappedGridMax_sq_le V a start hs hsT N z hg

/-- **Uncapped ENNReal finite-real-grid maximal comparison.**  Monotone
convergence is over the completed-count cap, not over a real-time partition. -/
theorem lintegral_qfbForwardResidualGridMax_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    (∫⁻ z, ENNReal.ofReal ((qfbForwardResidualGridMax V a start s hs z) ^ 2)
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2
        ∂dynkinQuenchedClockSkeletonLaw a.1 start)) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let E : ℝ :=
    8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z ∂P) +
      2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 ∂P)
  have hmeas (N : ℕ) : Measurable (fun z => ENNReal.ofReal
      ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2)) :=
    (measurable_qfbForwardCountCappedGridMax V hV a start hs T N).pow_const 2
      |>.ennreal_ofReal
  have hmono : Monotone (fun N z => ENNReal.ofReal
      ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2)) := by
    intro N M hNM z
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀
      (qfbForwardCountCappedGridMax_nonneg V a start hs T N z)
      (monotone_qfbForwardCountCappedGridMax V a start hs T hNM z) 2
  have hcap (N : ℕ) : (∫⁻ z, ENNReal.ofReal
      ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2) ∂P) ≤
      ENNReal.ofReal E := by
    have hFi := integrable_qfbForwardCountCappedGridMax_sq V hV hB a start hs hsT N
    rw [← ofReal_integral_eq_lintegral_ofReal hFi
      (ae_of_all _ fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (integral_qfbForwardCountCappedGridMax_sq_le V hV hB a start hs hsT N)
  change (∫⁻ z, ENNReal.ofReal ((qfbForwardResidualGridMax V a start s hs z) ^ 2)
    ∂P) ≤ ENNReal.ofReal E
  calc
    _ = ∫⁻ z, ⨆ N, ENNReal.ofReal
        ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2) ∂P := by
      apply lintegral_congr
      intro z
      exact (iSup_qfbForwardCountCappedGridMax_sq V a start hs T z).symm
    _ = ⨆ N, ∫⁻ z, ENNReal.ofReal
        ((qfbForwardCountCappedGridMax V a start s hs T N z) ^ 2) ∂P :=
      lintegral_iSup hmeas hmono
    _ ≤ ENNReal.ofReal E := iSup_le hcap

/-- **Real finite-grid maximal second-moment comparison.**  Integrability of
the uncapped maximum is proved from the finite ENNReal bound; no integrability
premise on the continuous-time or real-grid path maximum is assumed. -/
theorem integrable_and_integral_qfbForwardResidualGridMax_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    Integrable (fun z => (qfbForwardResidualGridMax V a start s hs z) ^ 2)
      (dynkinQuenchedClockSkeletonLaw a.1 start) ∧
    (∫ z, (qfbForwardResidualGridMax V a start s hs z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let G : QuenchedSpace → ℝ := qfbForwardResidualGridMax V a start s hs
  let E : ℝ :=
    8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z ∂P) +
      2 * (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 ∂P)
  have hlin := lintegral_qfbForwardResidualGridMax_sq_le V hV hB a start hs hsT
  have hfinite : (∫⁻ z, ENNReal.ofReal ((G z) ^ 2) ∂P) < ∞ :=
    hlin.trans_lt ENNReal.ofReal_lt_top
  have hGi : Integrable (fun z => (G z) ^ 2) P := by
    refine ⟨?_, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun z => sq_nonneg (G z))).2 hfinite⟩
    exact (measurable_qfbForwardResidualGridMax V hV a start hs).pow_const 2
      |>.aestronglyMeasurable
  have hbr0 : 0 ≤ ∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z ∂P :=
    integral_nonneg fun z => qfbTerminalBracket_nonneg V a start _ z
  have hU0 : 0 ≤ ∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 ∂P :=
    integral_nonneg fun z => sq_nonneg _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨hGi, ?_⟩
  have hof : ENNReal.ofReal (∫ z, (G z) ^ 2 ∂P) ≤ ENNReal.ofReal E := by
    rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun z => sq_nonneg _)]
    exact hlin
  exact (ENNReal.ofReal_le_ofReal_iff hE).mp hof

/-- Explicit deterministic unfinished-drift corollary.  Its `4*B*T` term is a
bound on the retained grid maximum, not a deletion of that term. -/
theorem integral_qfbForwardResidualGridMax_sq_le_explicit {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {s : Finset ℝ≥0} (hs : s.Nonempty) {T : ℝ≥0}
    (hsT : ∀ t ∈ s, t ≤ T) :
    (∫ z, (qfbForwardResidualGridMax V a start s hs z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  obtain ⟨hGi, hmain⟩ := integrable_and_integral_qfbForwardResidualGridMax_sq_le
    V hV hB a start hs hsT
  have hUi := integrable_qfbForwardUnfinishedGridMax_sq V hV hB a start hs hsT
  have hbound : (∫ z, (qfbForwardUnfinishedGridMax V a start s hs z) ^ 2 ∂P) ≤
      (4 * B * (T : ℝ)) ^ 2 := by
    calc
      _ ≤ ∫ _z : QuenchedSpace, (4 * B * (T : ℝ)) ^ 2 ∂P := by
        apply integral_mono hUi (integrable_const _)
        intro z
        exact pow_le_pow_left₀ (qfbForwardUnfinishedGridMax_nonneg V a start hs z)
          (qfbForwardUnfinishedGridMax_le V hB a start hs hsT z) 2
      _ = _ := by simp [P]
  nlinarith

end

end SquareIce.Analysis.O2ForwardRealTimeGridMaximal
