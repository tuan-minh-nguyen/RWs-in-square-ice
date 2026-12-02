/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
import SquareIce.Probability.TiledCorrectorBackwardGlobalAssembly
import SquareIce.Probability.TiledCorrectorForwardResidualOccupation

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Stopped completed arrivals for the original backward interval

The fixed-count original-law reversal is assembled before applying Doob's
inequality. Thus the count masses are not discarded and summed against an
unbounded sequence of separate bracket budgets. The uncapped adjoint maximum
is controlled by one bracket stopped at `firstArrivalAfter T`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardStoppedInterval

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- Naturally truncated stopped backward completed-arrival process. -/
def qfbBackwardStoppedRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) : QuenchedSpace → ℝ :=
  stoppedProcess (qfbBackwardRawProcess U V a start) τ N

/-- Naturally truncated stopped backward cumulative bracket. -/
def qfbBackwardStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) : QuenchedSpace → ℝ :=
  stoppedProcess (qfbBackwardCumulativeBracket U V a start) τ N

/-- Squared capped running maximum of the stopped backward raw process. -/
def qfbBackwardStoppedCompletedMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) : ℝ :=
  (partialSups (fun r z => ‖qfbBackwardStoppedRawProcess V a start τ r z‖) N z) ^ 2

/-- Uncapped squared running maximum through the real horizon's first
completed arrival. -/
def qfbAdjointStoppedCompletedMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal (qfbBackwardStoppedCompletedMaxSq V a start
    (firstArrivalAfter (T : ℝ)) N z)

@[simp] theorem qfbBackwardStoppedRawProcess_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) :
    qfbBackwardStoppedRawProcess V a start τ N z =
      qfbStoppedRawProcess (qfbReverseCurrent V) (qfbJointReverse a) start τ N z := by
  change stoppedProcess (qfbBackwardRawProcess U V a start) τ N z =
    stoppedProcess (qfbRawCompletedProcess (qfbReverseCurrent V) (qfbJointReverse a) start) τ N z
  rw [show qfbBackwardRawProcess U V a start =
    qfbRawCompletedProcess (qfbReverseCurrent V) (qfbJointReverse a) start from
      funext fun n => funext fun z => qfbBackwardRawProcess_eq_reverse V a start n z]

@[simp] theorem qfbBackwardStoppedBracket_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) :
    qfbBackwardStoppedBracket V a start τ N z =
      qfbStoppedBracket (qfbReverseCurrent V) (qfbJointReverse a) start τ N z := by
  change stoppedProcess (qfbBackwardCumulativeBracket U V a start) τ N z =
    stoppedProcess (qfbCumulativeBracket (qfbReverseCurrent V) (qfbJointReverse a) start) τ N z
  rw [show qfbBackwardCumulativeBracket U V a start =
    qfbCumulativeBracket (qfbReverseCurrent V) (qfbJointReverse a) start from
      funext fun n => funext fun z => qfbBackwardCumulativeBracket_eq_reverse V a start n z]

/-- Square integrability of a stopped finite running maximum. -/
theorem memLp_partialSups_qfbBackwardStoppedRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℕ} (hτ : IsStoppingTime completedJumpFiltration τ)
    (N : ℕ) :
    MemLp (fun z => partialSups (fun r z =>
      ‖qfbBackwardStoppedRawProcess V a start τ r z‖) N z) 2
      (qfbAdjointClockSkeletonLaw U a start) := by
  let R : ℕ → QuenchedSpace → ℝ := fun r z =>
    ‖qfbBackwardStoppedRawProcess V a start τ r z‖
  change MemLp (partialSups R N) 2 (qfbAdjointClockSkeletonLaw U a start)
  rw [partialSups_apply]
  refine Finset.sup'_induction _ _
    (p := fun g : QuenchedSpace → ℝ => MemLp g 2 (qfbAdjointClockSkeletonLaw U a start))
    (fun _ ha _ hb => ha.sup hb) ?_
  intro r _hr
  exact (memLp_stoppedProcess hτ (memLp_qfbBackwardRawProcess U V hV hB a start) r).norm

/-- Capped stopped Doob bound with the terminal bracket on the same adjoint
fibre. The proof transports the accepted forward optional-stopping theorem;
it does not condition a martingale on a count stratum. -/
theorem integral_qfbBackwardStoppedCompletedMaxSq_le_four_terminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (_hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (N : ℕ) :
    (∫ z, qfbBackwardStoppedCompletedMaxSq V a start
        (firstArrivalAfter (T : ℝ)) N z ∂qfbAdjointClockSkeletonLaw U a start) ≤
    4 * ∫ z, qfbBackwardTerminalBracket U V a start
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let τ := firstArrivalAfter (T : ℝ)
  let W := qfbReverseCurrent V
  let b := qfbJointReverse (U := U) a
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  have hWB : ∀ i c, ‖W i c‖ ≤ B := by
    intro i c
    change |V i (qfbJointReverse c)| ≤ B
    exact hB i (qfbJointReverse c)
  have hlaw : dynkinQuenchedClockSkeletonLaw b.1 start = P := by
    simpa only [P, b, qfbJointReverse] using
      (qfbAdjointClockSkeletonLaw_eq_dynkin_reverse U a start).symm
  have hdoob : (∫ z, qfbBackwardStoppedCompletedMaxSq V a start τ N z ∂P) ≤
      4 * ∫ z, qfbBackwardStoppedBracket V a start τ N z ∂P := by
    have h := integral_sq_partialSups_qfbStoppedRawProcess_le_four_stoppedBracket
      W hWB b start hτ N
    rw [hlaw] at h
    simpa only [qfbBackwardStoppedCompletedMaxSq, qfbBackwardStoppedRawProcess_eq_reverse,
      qfbBackwardStoppedBracket_eq_reverse] using h
  have hbrint : Integrable (qfbBackwardStoppedBracket V a start τ N) P := by
    rw [← hlaw]
    have heq : qfbBackwardStoppedBracket V a start τ N =
        qfbStoppedBracket W b start τ N := by
      funext z
      exact qfbBackwardStoppedBracket_eq_reverse V a start τ N z
    rw [heq]
    exact integrable_qfbStoppedBracket W hWB b start hτ N
  have htermint : Integrable (qfbBackwardTerminalBracket U V a start τ) P := by
    rw [← hlaw]
    have heq : qfbBackwardTerminalBracket U V a start τ =
        qfbTerminalBracket W b start τ := by
      funext z
      exact qfbBackwardTerminalBracket_eq_reverse V a start τ z
    rw [heq]
    exact integrable_qfbBracket_firstArrivalAfter W hWB b start T
  have hbr : (∫ z, qfbBackwardStoppedBracket V a start τ N z ∂P) ≤
      ∫ z, qfbBackwardTerminalBracket U V a start τ z ∂P := by
    apply integral_mono_ae hbrint htermint
    have hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw b.1 start, τ z ≠ ⊤ := by
      exact firstArrivalAfter_ne_top_ae b.1 start T
    rw [← hlaw]
    filter_upwards [ae_qfbStoppedBracket_le_terminal W b start hfin] with z hz
    rw [qfbBackwardStoppedBracket_eq_reverse, qfbBackwardTerminalBracket_eq_reverse]
    exact hz N
  exact hdoob.trans (mul_le_mul_of_nonneg_left hbr (by norm_num))

/-- The uncapped stopped maximum has one finite bracket budget. -/
theorem lintegral_qfbAdjointStoppedCompletedMaxSqENN_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbAdjointStoppedCompletedMaxSqENN V a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ENNReal.ofReal (4 * ∫ z, qfbBackwardTerminalBracket U V a start
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let τ := firstArrivalAfter (T : ℝ)
  let F : ℕ → QuenchedSpace → ℝ≥0∞ := fun N z =>
    ENNReal.ofReal (qfbBackwardStoppedCompletedMaxSq V a start τ N z)
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  have hmeas (N : ℕ) : AEMeasurable (F N) P := by
    have hm := (memLp_partialSups_qfbBackwardStoppedRawProcess
      V hV hB a start hτ N).integrable_sq.aestronglyMeasurable.aemeasurable
    exact hm.ennreal_ofReal
  have hmono : ∀ᵐ z ∂P, Monotone (fun N => F N z) := by
    filter_upwards [] with z
    intro N M hNM
    apply ENNReal.ofReal_le_ofReal
    unfold qfbBackwardStoppedCompletedMaxSq
    have hnon : 0 ≤ partialSups (fun r z =>
        ‖qfbBackwardStoppedRawProcess V a start τ r z‖) N z := by
      rw [Pi.partialSups_apply]
      exact (norm_nonneg _).trans (le_partialSups_of_le
        (fun r => ‖qfbBackwardStoppedRawProcess V a start τ r z‖) (Nat.zero_le N))
    simp only [Pi.partialSups_apply] at hnon ⊢
    exact pow_le_pow_left₀ hnon (partialSups_monotone _ hNM) 2
  have hcap (N : ℕ) : (∫⁻ z, F N z ∂P) ≤
      ENNReal.ofReal (4 * ∫ z, qfbBackwardTerminalBracket U V a start τ z ∂P) := by
    have hi := (memLp_partialSups_qfbBackwardStoppedRawProcess
      V hV hB a start hτ N).integrable_sq
    change (∫⁻ z, ENNReal.ofReal (qfbBackwardStoppedCompletedMaxSq V a start τ N z) ∂P) ≤ _
    unfold qfbBackwardStoppedCompletedMaxSq
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (integral_qfbBackwardStoppedCompletedMaxSq_le_four_terminalBracket
        V hV hB a start T N)
  change (∫⁻ z, ⨆ N, F N z ∂P) ≤ _
  rw [lintegral_iSup' hmeas hmono]
  exact iSup_le hcap

/-- On a good successor-count stratum, the fixed reversed completed maximum
is dominated by the uncapped maximum stopped at the real horizon. -/
theorem qfbFiniteCompletedMaxSqENN_le_adjointStopped {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ≥0)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcount : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbFiniteCompletedMaxSqENN V (qfbFiniteClockPathChoiceData U a start k z) ≤
      qfbAdjointStoppedCompletedMaxSqENN V a start T z := by
  let τ := firstArrivalAfter (T : ℝ)
  let S := partialSups (fun r z => ‖qfbBackwardRawProcess U V a start r z‖) (k + 1) z
  let R := partialSups (fun r z => ‖qfbBackwardStoppedRawProcess V a start τ r z‖)
    (k + 1) z
  have hSR : S ≤ R := by
    dsimp only [S, R]
    rw [Pi.partialSups_apply, Pi.partialSups_apply]
    apply partialSups_le
    intro r hr
    have hcount' : ClockBridge.realizedCount z.1 T = k + 1 := by
      exact hcount
    have hrτ : (r : WithTop ℕ) ≤ τ z := by
      rw [show τ z = firstArrivalAfter (T : ℝ) z from rfl,
        firstArrivalAfter_eq_realizedCount_add_one z hg T, hcount']
      exact_mod_cast (show r ≤ k + 1 + 1 by omega)
    calc
      ‖qfbBackwardRawProcess U V a start r z‖ =
          ‖qfbBackwardStoppedRawProcess V a start τ r z‖ := by
        rw [qfbBackwardStoppedRawProcess, stoppedProcess_eq_of_le (i := r) hrτ]
      _ ≤ partialSups (fun x => ‖qfbBackwardStoppedRawProcess V a start τ x z‖)
          (k + 1) :=
        le_partialSups_of_le
          (fun r => ‖qfbBackwardStoppedRawProcess V a start τ r z‖) hr
  have hS : 0 ≤ S := by
    dsimp only [S]
    rw [Pi.partialSups_apply]
    exact (norm_nonneg _).trans
      (le_partialSups_of_le (fun r => ‖qfbBackwardRawProcess U V a start r z‖)
        (Nat.zero_le (k + 1)))
  have hsquare : S ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hS hSR 2
  unfold qfbFiniteCompletedMaxSqENN qfbAdjointStoppedCompletedMaxSqENN
  rw [qfbFiniteCompletedMaxSq_adjoint]
  calc
    ENNReal.ofReal ((partialSups (fun r z =>
        ‖qfbBackwardRawProcess U V a start r z‖) (k + 1) z) ^ 2) =
        ENNReal.ofReal (S ^ 2) := rfl
    _ ≤ ENNReal.ofReal (R ^ 2) := ENNReal.ofReal_le_ofReal hsquare
    _ ≤ ⨆ N, ENNReal.ofReal (qfbBackwardStoppedCompletedMaxSq V a start τ N z) :=
      le_iSup (fun N => ENNReal.ofReal
        (qfbBackwardStoppedCompletedMaxSq V a start τ N z)) (k + 1)

end

end SquareIce.Probability.OriginalBackwardStoppedInterval


set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Joint measurability and annealed assembly of the stopped backward channel
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardStoppedLaw

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
open SquareIce.Probability.OriginalBackwardStoppedInterval

/-- Joint measurability of a fixed backward completed-arrival prefix in the
initial augmented state and the original clock/choice trajectory. -/
theorem measurable_uncurry_qfbBackwardRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (N : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardRawProcess U V q.1 start N q.2) := by
  have hstate (k : ℕ) : Measurable (fun q :
      (Environment × GridOffset U) × QuenchedSpace =>
      tiledSkeletonState U q.1 start q.2.2 k) := by
    have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (measurable_tiledSkeletonState_uncurry U start k).comp hpair
  have hjump (k : ℕ) : Measurable (fun q :
      (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJump V (tiledSkeletonState U q.1 start q.2.2 k) (q.2.2 k)) := by
    have hchoice : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        q.2.2 k) := (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    exact (residualIntegrability_measurable_signedJump_uncurried V hV).comp
      ((hstate k).prodMk hchoice)
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardRawProcess U V q.1 start N q.2) = fun q =>
      qfbSignedJumpSum U V q.1 start N q.2.2 -
        ∑ k ∈ Finset.range N, q.2.1 k * qfbBackwardCompensator U V
          (tiledSkeletonState U q.1 start q.2.2 k) by
    funext q
    exact qfbBackwardRawProcess_eq_jumpSum_sub U V q.1 start N q.2]
  apply Measurable.sub
  · unfold qfbSignedJumpSum
    exact Finset.measurable_sum _ fun k _hk => hjump k
  · apply Finset.measurable_sum
    intro k _hk
    have hclock : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        q.2.1 k) := (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    exact hclock.mul ((measurable_qfbBackwardCompensator V hV).comp (hstate k))

/-- Generic-product measurability of the first-arrival time. This direct proof
avoids identifying the filtration's internal measurable-space instance with
the generic product instance. -/
theorem measurable_firstArrivalAfter_of_nonneg {s : ℝ} (_hs : 0 ≤ s) :
    Measurable (firstArrivalAfter s) := by
  classical
  have harr (k : ℕ) : Measurable (fun z : QuenchedSpace =>
      SquareIce.PoissonRestart.arrival quenchedGap k z) := by
    unfold SquareIce.PoissonRestart.arrival quenchedGap
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_pi_apply j).comp measurable_fst
  have hle (n : ℕ) : MeasurableSet {z : QuenchedSpace |
      firstArrivalAfter s z ≤ (n : WithTop ℕ)} := by
    have hset : {z : QuenchedSpace | firstArrivalAfter s z ≤ (n : WithTop ℕ)} =
        ⋃ k ∈ Finset.range (n + 1),
          {z | s < SquareIce.PoissonRestart.arrival quenchedGap k z} := by
      ext z
      change firstArrivalAfter s z ≤ (n : WithTop ℕ) ↔ _
      rw [firstArrivalAfter_le_iff]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff]
      constructor <;> rintro ⟨k, hk, hks⟩ <;> exact ⟨k, by omega, hks⟩
    rw [hset]
    exact MeasurableSet.biUnion (Set.to_countable _)
      (fun k _hk => (harr k) measurableSet_Ioi)
  apply measurable_to_countable'
  intro n
  induction n using WithTop.recTopCoe with
  | top =>
      have htop : {z : QuenchedSpace | firstArrivalAfter s z = ⊤} =
          (⋃ k : ℕ, {z | s < SquareIce.PoissonRestart.arrival quenchedGap k z})ᶜ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        unfold firstArrivalAfter
        split_ifs with h
        · simp [h]
        · simp [h]
      change MeasurableSet {z : QuenchedSpace | firstArrivalAfter s z = ⊤}
      rw [htop]
      exact (MeasurableSet.iUnion fun k => (harr k) measurableSet_Ioi).compl
  | coe n =>
      cases n with
      | zero =>
          have heq : {z : QuenchedSpace | firstArrivalAfter s z = (0 : WithTop ℕ)} =
              {z | firstArrivalAfter s z ≤ (0 : WithTop ℕ)} := by
            ext z
            simp
          change MeasurableSet {z : QuenchedSpace | firstArrivalAfter s z = (0 : WithTop ℕ)}
          rw [heq]
          exact hle 0
      | succ a =>
          have heq : {z : QuenchedSpace | firstArrivalAfter s z = ((a + 1 : ℕ) : WithTop ℕ)} =
              {z | firstArrivalAfter s z ≤ ((a + 1 : ℕ) : WithTop ℕ)} \
              {z | firstArrivalAfter s z ≤ (a : WithTop ℕ)} := by
            ext z
            cases hval : firstArrivalAfter s z using WithTop.recTopCoe with
            | top =>
                simp only [hval, Set.mem_sdiff, Set.mem_ofPred_eq]
                constructor
                · intro htop
                  exact (WithTop.top_ne_coe htop).elim
                · rintro ⟨hle, -⟩
                  simp at hle
            | coe m =>
                simp only [hval, Set.mem_sdiff, Set.mem_ofPred_eq]
                constructor
                · intro hEq
                  have hm : m = a + 1 := WithTop.coe_eq_coe.mp hEq
                  subst m
                  refine ⟨le_rfl, ?_⟩
                  intro hle
                  have hle' : a + 1 ≤ a := WithTop.coe_le_coe.mp hle
                  omega
                · rintro ⟨hle, hnle⟩
                  have hm1 : m ≤ a + 1 := WithTop.coe_le_coe.mp hle
                  have hm2 : ¬m ≤ a := fun h => hnle (WithTop.coe_le_coe.mpr h)
                  have hm : m = a + 1 := by omega
                  exact WithTop.coe_eq_coe.mpr hm
          change MeasurableSet {z : QuenchedSpace |
            firstArrivalAfter s z = ((a + 1 : ℕ) : WithTop ℕ)}
          rw [heq]
          exact (hle (a + 1)).diff (hle a)

/-- Joint measurability of a naturally capped stopped backward value. The
finite index decomposition is valid also on the fallback non-good clock. -/
theorem measurable_uncurry_qfbBackwardStoppedRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (N : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardStoppedRawProcess V q.1 start (firstArrivalAfter (T : ℝ))
        N q.2) := by
  let τ := firstArrivalAfter (T : ℝ)
  let idx : ((Environment × GridOffset U) × QuenchedSpace) → ℕ := fun q =>
    (min (N : WithTop ℕ) (τ q.2)).untopA
  have hτ : Measurable τ := measurable_firstArrivalAfter_of_nonneg T.coe_nonneg
  have hidx : Measurable idx := (measurable_const.min (hτ.comp measurable_snd)).untopA
  have hmem (q : (Environment × GridOffset U) × QuenchedSpace) :
      idx q ∈ Finset.range (N + 1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (WithTop.untopA_le (min_le_left (N : WithTop ℕ) (τ q.2)))
  have hpoint (q : (Environment × GridOffset U) × QuenchedSpace) :
      qfbBackwardRawProcess U V q.1 start (idx q) q.2 =
        ∑ m ∈ Finset.range (N + 1), if idx q = m then
          qfbBackwardRawProcess U V q.1 start m q.2 else 0 := by
    symm
    simpa using (Finset.sum_eq_single_of_mem
      (s := Finset.range (N + 1))
      (f := fun m => if idx q = m then qfbBackwardRawProcess U V q.1 start m q.2 else 0)
      (idx q) (hmem q) (fun b _hb hbne => by simp [Ne.symm hbne]))
  change Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
    qfbBackwardRawProcess U V q.1 start (idx q) q.2)
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardRawProcess U V q.1 start (idx q) q.2) = fun q =>
      ∑ m ∈ Finset.range (N + 1), if idx q = m then
        qfbBackwardRawProcess U V q.1 start m q.2 else 0 from
    funext hpoint]
  apply Finset.measurable_sum
  intro m _hm
  exact (measurable_uncurry_qfbBackwardRawProcess V hV start m).ite
    (hidx (measurableSet_singleton m)) measurable_const

/-- Joint measurability of a capped stopped squared running maximum. -/
theorem measurable_uncurry_qfbBackwardStoppedCompletedMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (N : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ENNReal.ofReal (qfbBackwardStoppedCompletedMaxSq V q.1 start
        (firstArrivalAfter (T : ℝ)) N q.2)) := by
  have hstop (r : ℕ) := measurable_uncurry_qfbBackwardStoppedRawProcess
    V hV start T r
  have hsup (q : (Environment × GridOffset U) × QuenchedSpace) :
      partialSups (fun r z => ‖qfbBackwardStoppedRawProcess V q.1 start
        (firstArrivalAfter (T : ℝ)) r z‖) N q.2 =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun r => ‖qfbBackwardStoppedRawProcess V q.1 start
          (firstArrivalAfter (T : ℝ)) r q.2‖) := by
    rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
  apply Measurable.ennreal_ofReal
  unfold qfbBackwardStoppedCompletedMaxSq
  apply Measurable.pow_const
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      partialSups (fun r z => ‖qfbBackwardStoppedRawProcess V q.1 start
        (firstArrivalAfter (T : ℝ)) r z‖) N q.2) = fun q =>
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun r => ‖qfbBackwardStoppedRawProcess V q.1 start
          (firstArrivalAfter (T : ℝ)) r q.2‖) from funext hsup]
  exact Finset.measurable_range_sup'' (fun r _hr => (hstop r).norm)

/-- The uncapped stopped maximum is jointly measurable. -/
theorem measurable_uncurry_qfbAdjointStoppedCompletedMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) :
    Measurable (Function.uncurry fun a z =>
      qfbAdjointStoppedCompletedMaxSqENN V a start T z) := by
  unfold qfbAdjointStoppedCompletedMaxSqENN
  apply Measurable.iSup
  intro N
  exact measurable_uncurry_qfbBackwardStoppedCompletedMaxSqENN V hV start T N

/-- The original positive-count reversed maxima have one stopped-bracket
budget on the annealed law. The sum is moved inside the environment integral
before Doob is used. -/
theorem lintegral_originalReversedCompletedMaxSqENN_positive_le_stoppedBracket
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (4 * ∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞ := fun a z =>
    qfbAdjointStoppedCompletedMaxSqENN V a 0 T z
  have hF : Measurable (uncurry F) :=
    measurable_uncurry_qfbAdjointStoppedCompletedMaxSqENN V hV 0 T
  have hk (k : ℕ) :
      (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
        qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) q
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    let H := qfbFiniteCompletedMaxSqENN (k := k) V
    calc
      _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
          H (qfbFiniteClockPathChoiceData U a 0 k z)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
        apply lintegral_restrict_original_eq_adjoint_of_pointwise
          D U start k (T : ℝ) _ H (measurable_qfbFiniteCompletedMaxSqENN V hV)
        intro q _hg _hcount
        rfl
      _ ≤ _ := by
        apply lintegral_mono
        intro a
        have hgfull : ∀ᵐ z ∂qfbAdjointClockSkeletonLaw U a 0, GoodRateTwoGaps z.1 := by
          rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
          exact PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
            (SquareIce.reverse a.1) 0
        have hS : MeasurableSet {z : QuenchedSpace |
            (realizedJumpClock z.1).count (T : ℝ) = k + 1} :=
          measurableSet_quenched_realizedCount_eq (T : ℝ) (k + 1)
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hgfull, ae_restrict_mem hS] with z hg hz
        exact qfbFiniteCompletedMaxSqENN_le_adjointStopped V a 0 k T z hg hz
  calc
    _ ≤ ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      ENNReal.tsum_le_tsum hk
    _ = ∫⁻ a, ∑' k : ℕ, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      symm
      apply lintegral_tsum
      intro k
      exact (measurable_adjoint_restricted_lintegral U 0 (T : ℝ) (k + 1) F hF).aemeasurable
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      symm
      exact OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        (qfbAdjointClockSkeletonLaw U a 0)
        (fun z => (realizedJumpClock z.1).count (T : ℝ))
        ((ContinuousNaturalFiltration.measurable_realizedCount T).comp measurable_fst) (F a)
    _ ≤ ∫⁻ a, ∫⁻ z, F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      apply lintegral_mono
      intro a
      exact lintegral_qfbAdjointStoppedCompletedMaxSqENN_le V hV hB a 0 T

end

end SquareIce.Probability.OriginalBackwardStoppedLaw


namespace SquareIce.Probability.OriginalBackwardRealInterval

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- The reversed unfinished age is nonnegative and at most the real horizon.
On an interior cell it is the time to the next original arrival; on the final
clipped cell it is exactly `T - t`. -/
theorem qfbOriginalReversedAge_nonneg_and_le
    (T : ℝ≥0) (k : ℕ) (t : ℝ≥0) (ht : t ≤ T)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    0 ≤ qfbOriginalHorizonDuration (T : ℝ) z.1 k
        ((realizedJumpClock z.1).count (t : ℝ)) -
      ((t : ℝ) - (realizedJumpClock z.1).holdingStart
        ((realizedJumpClock z.1).count (t : ℝ))) ∧
    qfbOriginalHorizonDuration (T : ℝ) z.1 k
        ((realizedJumpClock z.1).count (t : ℝ)) -
      ((t : ℝ) - (realizedJumpClock z.1).holdingStart
        ((realizedJumpClock z.1).count (t : ℝ))) ≤ (T : ℝ) := by
  let c := realizedJumpClock z.1
  let n := c.count (t : ℝ)
  have hn : n ≤ k + 1 := by
    dsimp only [n]
    rw [← hcountT]
    exact c.monotone_count (by exact_mod_cast ht)
  by_cases hnlast : n = k + 1
  · have hAge : qfbOriginalHorizonDuration (T : ℝ) z.1 k (k + 1) =
        (T : ℝ) - c.holdingStart (k + 1) := by
        rw [qfbOriginalHorizonDuration_last,
          ← reverseRateTwoClockPrefix_first_holdingAge (k := k) (T : ℝ) hg]
        rfl
    change 0 ≤ qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
      ((t : ℝ) - c.holdingStart n) ∧
      qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
        ((t : ℝ) - c.holdingStart n) ≤ (T : ℝ)
    rw [hnlast, hAge]
    have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    constructor <;> linarith
  · have hnlt : n < k + 1 := by omega
    have hjump : c.jumpTime n ≤ (T : ℝ) := by
      apply c.jumpTime_le_of_lt_count
      rw [hcountT]
      exact hnlt
    have hd : qfbOriginalHorizonDuration (T : ℝ) z.1 k n = c.holdingTime n := by
      dsimp only [c]
      rw [qfbOriginalHorizonDuration_of_lt (T : ℝ) z.1 hnlt,
        realizedJumpClock_of_good z.1 hg,
        goodJumpClock_holdingTime_eq_quenchedGap z hg]
      rfl
    have hnext : (t : ℝ) < c.jumpTime n := c.lt_jumpTime_count (t : ℝ)
    change 0 ≤ qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
      ((t : ℝ) - c.holdingStart n) ∧
      qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
        ((t : ℝ) - c.holdingStart n) ≤ (T : ℝ)
    rw [hd]
    unfold JumpClock.holdingTime
    constructor <;> linarith [t.coe_nonneg]

/-- A reversed-cell residual is its completed-arrival value minus the literal
unfinished-age drift. -/
theorem qfbOriginalAdjointClockCellResidual_eq_ageZero_sub {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (k : ℕ) (t : ℝ≥0)
    (z : QuenchedSpace) :
    qfbOriginalAdjointClockCellResidual V a start T k t z =
      qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) (k + 1)
        (k + 1 - (realizedJumpClock z.1).count (t : ℝ)) 0 -
      (qfbOriginalHorizonDuration (T : ℝ) z.1 k
          ((realizedJumpClock z.1).count (t : ℝ)) -
        ((t : ℝ) - (realizedJumpClock z.1).holdingStart
          ((realizedJumpClock z.1).count (t : ℝ)))) *
      qfbBackwardCompensator U V
        (tiledSkeletonState U
          (tiledSkeletonState U a start z.2 (k + 1)) 0
          (qfbReverseChoices (k + 1) z.2)
          (k + 1 - (realizedJumpClock z.1).count (t : ℝ))) := by
  unfold qfbOriginalAdjointClockCellResidual qfbFiniteAdjointCellResidualOnReverse
  ring

/-- The full reversed-cell real-interval maximum is bracket-ready: its only
additional term is the exact unfinished-age budget. -/
theorem qfbOriginalAdjointClockCellIntervalMaxSqENN_le_completed_add_drift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (k : ℕ)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z ≤
      2 * qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) (a, z) +
      2 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
  have hBabs : ∀ i b, |V i b| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB
  have hB0 : 0 ≤ B := (norm_nonneg (V 0 a)).trans (hB 0 a)
  unfold qfbOriginalAdjointClockCellIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  let N := k + 1
  let n := (realizedJumpClock z.1).count (t : ℝ)
  let r := N - n
  let w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) :=
    (reverseClockPrefix (T : ℝ) (rateTwoClockPrefix k z.1),
      ((qfbFiniteStatePath U a start z.2 N) ∘ Fin.rev,
        fun j => qfbReverseChoices N z.2 j.1))
  let S := partialSups (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖) N
  let age := qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
    ((t : ℝ) - (realizedJumpClock z.1).holdingStart n)
  let d := qfbBackwardCompensator U V
    (tiledSkeletonState U (tiledSkeletonState U a start z.2 N) 0
      (qfbReverseChoices N z.2) r)
  have hn : n ≤ N := by
    dsimp only [n, N]
    rw [← hcountT]
    exact (realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)
  have hr : r ≤ N := Nat.sub_le _ _
  have hAge : 0 ≤ age ∧ age ≤ (T : ℝ) :=
    qfbOriginalReversedAge_nonneg_and_le T k t ht z hg hcountT
  have hd : ‖d‖ ≤ 4 * B := by
    exact norm_qfbBackwardCompensator_le U V hBabs _
  have hcompleted : qfbFiniteCompletedResidualOnPrefix V w r =
      qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 := by
    exact qfbFiniteCompletedResidualOnPrefix_eq_reverseCell
      V a start z.2 (T : ℝ) z.1 k r hr
  have hzero : ‖qfbFiniteAdjointCellResidualOnReverse V a start z.2
      (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0‖ ≤ S := by
    rw [← hcompleted]
    exact le_partialSups_of_le (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖) hr
  have hS : 0 ≤ S := (norm_nonneg _).trans
    (le_partialSups_of_le (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖)
      (Nat.zero_le N))
  have hprod : ‖age * d‖ ≤ (T : ℝ) * (4 * B) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hAge.1]
    exact mul_le_mul hAge.2 hd (norm_nonneg _) T.coe_nonneg
  have hcell : qfbOriginalAdjointClockCellResidual V a start T k t z =
      qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 - age * d := by
    exact qfbOriginalAdjointClockCellResidual_eq_ageZero_sub V a start T k t z
  have hnorm : ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ≤
      S + (4 * B * (T : ℝ)) := by
    rw [hcell]
    calc
      _ ≤ ‖qfbFiniteAdjointCellResidualOnReverse V a start z.2
          (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0‖ + ‖age * d‖ :=
        norm_sub_le _ _
      _ ≤ S + (T : ℝ) * (4 * B) := add_le_add hzero hprod
      _ = S + (4 * B * (T : ℝ)) := by ring
  have hright : 0 ≤ S + (4 * B * (T : ℝ)) := by positivity
  have hsquare : ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ^ 2 ≤
      2 * S ^ 2 + 2 * (4 * B * (T : ℝ)) ^ 2 := by
    have hbound := (sq_le_sq₀ (norm_nonneg _) hright).2 hnorm
    nlinarith [sq_nonneg (S - 4 * B * (T : ℝ))]
  calc
    ENNReal.ofReal ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ^ 2 =
        ENNReal.ofReal (‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ^ 2) :=
      (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    _ ≤ ENNReal.ofReal (2 * S ^ 2 + 2 * (4 * B * (T : ℝ)) ^ 2) :=
      ENNReal.ofReal_le_ofReal hsquare
    _ = 2 * ENNReal.ofReal (S ^ 2) + 2 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ = 2 * qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) (a, z) +
        2 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := rfl

/-- On every good positive-count stratum, the literal original real-interval
maximum is controlled by its terminal value, the stopped completed maximum,
and the unfinished-age budget. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_sharp_channel {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (k : ℕ)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      2 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
      4 * qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) (a, z) +
      4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
  have hbase := qfbOriginalBackwardResidualIntervalMaxSqENN_le_terminal_add_clockCell
    V a start T k z hg hcountT
  have hcell := qfbOriginalAdjointClockCellIntervalMaxSqENN_le_completed_add_drift
    V hB a start T k z hg hcountT
  calc
    _ ≤ 2 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z := hbase
    _ ≤ 2 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * (2 * qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) (a, z) +
          2 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2)) :=
      add_le_add le_rfl (mul_le_mul_right hcell 2)
    _ = _ := by ring

end

end SquareIce.Probability.OriginalBackwardRealInterval


namespace SquareIce.Probability.OriginalBackwardTerminalBudget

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
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

/-- Fixed-time forward residual energy is bounded by the literal stopped
bracket. The mean-zero second-moment defect and the stopped isometry are used
exactly as in the established occupation identity; the overshoot is only
removed by a nonnegative inequality. -/
theorem integral_qfbForwardResidual_sq_le_terminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫ z, (qfbForwardResidual U V a start (T : ℝ) z) ^ 2
      ∂independentQuenchedLaw a.1 start) ≤
    ∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
      ∂independentQuenchedLaw a.1 start := by
  by_cases hzero : T = 0
  · subst T
    simp only [NNReal.coe_zero]
    have hR : (fun z => (qfbForwardResidual U V a start (0 : ℝ) z) ^ 2) =
        fun _z => (0 : ℝ) := by
      funext z
      rw [qfbForwardResidual_apply_zero]
      simp
    rw [hR]
    simp only [integral_zero]
    exact integral_nonneg (fun z => qfbTerminalBracket_nonneg V a start _ z)
  · have hs : 0 < T := pos_iff_ne_zero.mpr hzero
    let P := independentQuenchedLaw a.1 start
    let X := fun z => (qfbForwardResidual U V a start (T : ℝ) z) ^ 2
    let M := stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter (T : ℝ))
    let C := stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter (T : ℝ))
    let W := qfbRealizedOvershootBracket V a start T
    let D := qfbRealizedSecondMomentDefect V a start T
    have hsq : (fun z => X z) =ᵐ[P] fun z => (M z) ^ 2 + (D z - W z) :=
      qfbForwardResidual_sq_ae_eq_stopped_add_defect_sub_overshoot V a start T
    have hMtwo : MemLp M 2 P := memLp_qfbRawCompletedProcess_firstArrivalAfter_two V hB a start T
    have hMi : Integrable (fun z => (M z) ^ 2) P := hMtwo.integrable_sq
    have hCi : Integrable C P := by
      dsimp only [C, P]
      rw [independentQuenchedLaw_eq_dynkin]
      exact integrable_qfbBracket_firstArrivalAfter V hB a start T
    have hWi : Integrable W P := integrable_qfbRealizedOvershootBracket V hB a start hs
    have hDi : Integrable D P := integrable_qfbRealizedSecondMomentDefect V hB a start hs
    have hW0 : ∀ᵐ z ∂P, 0 ≤ W z := by
      filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
        a.1 start] with z hg
      let k := (goodJumpClock z.1 hg).count (T : ℝ)
      have hk : z ∈ quenchedStraddle (T : ℝ) k := mem_quenchedStraddle_count z hg T.coe_nonneg
      have hc : realTimeStratifiedCount T z = k :=
        realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hk, hg⟩
      unfold W qfbRealizedOvershootBracket
      rw [hc]
      exact mul_nonneg (sub_nonneg.mpr hk.2.le) (qfbForwardBracketDensity_nonneg U V _)
    have hopt : (∫ z, (M z) ^ 2 ∂P) = ∫ z, C z ∂P := by
      dsimp only [M, C, P]
      rw [independentQuenchedLaw_eq_dynkin]
      exact integral_qfbRawCompletedProcess_firstArrivalAfter_sq V hB a start T
    have hDzero : (∫ z, D z ∂P) = 0 :=
      integral_qfbRealizedSecondMomentDefect V hB a start hs
    have hbase : (∫ z, X z ∂P) = ∫ z, (C z - W z) ∂P := by
      calc
        _ = ∫ z, ((M z) ^ 2 + (D z - W z)) ∂P := integral_congr_ae hsq
        _ = (∫ z, (M z) ^ 2 ∂P) + ∫ z, (D z - W z) ∂P :=
          integral_add hMi (hDi.sub hWi)
        _ = (∫ z, (M z) ^ 2 ∂P) + ((∫ z, D z ∂P) - ∫ z, W z ∂P) := by
          rw [integral_sub hDi hWi]
        _ = (∫ z, C z ∂P) - ∫ z, W z ∂P := by rw [hopt, hDzero]; ring
        _ = _ := (integral_sub hCi hWi).symm
    calc
      (∫ z, (qfbForwardResidual U V a start (T : ℝ) z) ^ 2 ∂P) =
          ∫ z, (C z - W z) ∂P := hbase
      _ = (∫ z, C z ∂P) - ∫ z, W z ∂P := integral_sub hCi hWi
      _ ≤ ∫ z, C z ∂P := sub_le_self _ (integral_nonneg_of_ae hW0)

/-- Adjoint terminal energy has the same stopped-bracket bound after the
exact arrow-reversal transport. -/
theorem integral_qfbAdjointResidual_sq_le_terminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫ z, (qfbAdjointResidual U V a start (T : ℝ) z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ∫ z, qfbBackwardTerminalBracket U V a start (firstArrivalAfter (T : ℝ)) z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  let W := qfbReverseCurrent V
  let b := qfbJointReverse (U := U) a
  have hWB : ∀ i c, ‖W i c‖ ≤ B := by
    intro i c
    exact hB i (qfbJointReverse c)
  have h := integral_qfbForwardResidual_sq_le_terminalBracket W hWB b start T
  rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
  calc
    _ = ∫ z, (qfbForwardResidual U W b start (T : ℝ) z) ^ 2
        ∂independentQuenchedLaw b.1 start := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [qfbForwardResidual_reverseCurrent_reverse]
    _ ≤ ∫ z, qfbTerminalBracket W b start (firstArrivalAfter (T : ℝ)) z
        ∂independentQuenchedLaw b.1 start := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [qfbBackwardTerminalBracket_eq_reverse]

/-- ENNReal form of the adjoint terminal stopped-bracket estimate. -/
theorem lintegral_qfbAdjointResidual_sq_le_terminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, ENNReal.ofReal ((qfbAdjointResidual U V a start (T : ℝ) z) ^ 2)
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a start
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) := by
  have hR := zeroAssembly_integrable_qfbAdjointResidual_sq V hV hB a start T.coe_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hR
    (Eventually.of_forall fun z => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (integral_qfbAdjointResidual_sq_le_terminalBracket V hB a start T)

/-- All positive original terminal strata fit under one adjoint stopped
bracket budget. -/
theorem lintegral_originalTerminal_positive_le_stoppedBracket
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      ENNReal.ofReal ‖qfbBackwardResidual U V q.1 start (T : ℝ) q.2‖ ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞ := fun a z =>
    ENNReal.ofReal ((qfbAdjointResidual U V a 0 (T : ℝ) z) ^ 2)
  have hF : Measurable (uncurry F) := ENNReal.measurable_ofReal.comp
    ((zeroAssembly_measurable_qfbAdjointResidual V hV 0 T.coe_nonneg).pow_const 2)
  have hk (k : ℕ) :
      (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
        ENNReal.ofReal ‖qfbBackwardResidual U V q.1 start (T : ℝ) q.2‖ ^ 2
        ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    have h := lintegral_restrict_qfbBackwardResidual_sq_eq_adjoint
      D U V hV start k T.coe_nonneg
    calc
      _ = ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
          ENNReal.ofReal ((qfbBackwardResidual U V q.1 start (T : ℝ) q.2) ^ 2)
          ∂tiledAugmentedQuenchedLaw D U start := by
        apply lintegral_congr
        intro q
        rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
        simp only [Real.norm_eq_abs, sq_abs]
      _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
          ENNReal.ofReal ((qfbAdjointResidual U V a 0 (T : ℝ) z) ^ 2)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := h
      _ = _ := rfl
  calc
    _ = ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := tsum_congr hk
    _ = ∫⁻ a, ∑' k : ℕ, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      symm
      apply lintegral_tsum
      intro k
      exact (measurable_adjoint_restricted_lintegral U 0 (T : ℝ) (k + 1) F hF).aemeasurable
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      symm
      exact OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        (qfbAdjointClockSkeletonLaw U a 0)
        (fun z => (realizedJumpClock z.1).count (T : ℝ))
        ((ContinuousNaturalFiltration.measurable_realizedCount T).comp measurable_fst) (F a)
    _ ≤ ∫⁻ a, ∫⁻ z, F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      apply lintegral_mono
      intro a
      exact lintegral_qfbAdjointResidual_sq_le_terminalBracket V hV hB a 0 T

end

end SquareIce.Probability.OriginalBackwardTerminalBudget


namespace SquareIce.Probability.OriginalBackwardAnnealedInterval

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
open SquareIce.Probability.OriginalBackwardStoppedLaw
open SquareIce.Probability.OriginalBackwardRealInterval
open SquareIce.Probability.OriginalBackwardTerminalBudget

/-- Positive-count original backward real-interval control with one annealed
stopped-bracket budget and the exact positive-stratum unfinished-drift mass.
The constant `18` records the terminal/triangle decomposition; this is not
presented as the manuscript's sharp `8I + (2 - exp(-2T))D` estimate. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    18 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) *
      (tiledAugmentedQuenchedLaw D U start
        {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let N : ((Environment × GridOffset U) × QuenchedSpace) → ℕ := fun q =>
    (realizedJumpClock q.2.1).count (T : ℝ)
  let S : ℕ → Set ((Environment × GridOffset U) × QuenchedSpace) := fun k =>
    {q | N q = k + 1}
  let S0 : Set ((Environment × GridOffset U) × QuenchedSpace) := {q | N q = 0}ᶜ
  let C := ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2)
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let Q : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ‖qfbBackwardResidual U V q.1 start (T : ℝ) q.2‖ ^ 2
  let R : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) q
  let A := ∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
    ∂jointLaw D U
  have hN : Measurable N := measurable_augmented_realizedCount U (T : ℝ)
  have hQ : Measurable Q := by
    have hres : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbBackwardResidual U V q.1 start (T : ℝ) q.2) :=
      (measurable_qfbSignedJumpSum V hV start (T : ℝ)).neg.sub
        (measurable_qfbCurrentOccupation (qfbBackwardCompensator U V)
          (measurable_qfbBackwardCompensator V hV) start T.coe_nonneg)
    exact hres.norm.ennreal_ofReal.pow_const 2
  have hR (k : ℕ) : Measurable (R k) := by
    have hdata : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (reverseClockPrefix (T : ℝ) (rateTwoClockPrefix k q.2.1),
          ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
            fun (j : Fin (k + 1)) => qfbReverseChoices (k + 1) q.2.2 j.val))) := by
      exact ((continuous_reverseClockPrefix (T : ℝ)).measurable.comp
        ((measurable_rateTwoClockPrefix k).comp
          (measurable_fst.comp measurable_snd))).prodMk
        (((measurable_qfbReverseFiniteStatePath U (k + 1)).comp
          ((measurable_qfbFiniteStatePath_joint U start (k + 1)).comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp
            ((measurable_qfbReverseChoices (k + 1)).comp
              (measurable_snd.comp measurable_snd))))
    exact (measurable_qfbFiniteCompletedMaxSqENN V hV).comp hdata
  have hk (k : ℕ) :
      (∫⁻ q in S k, H q ∂P) ≤
      2 * (∫⁻ q in S k, Q q ∂P) + 4 * (∫⁻ q in S k, R k q ∂P) +
        4 * C * P (S k) := by
    have hS : MeasurableSet (S k) := hN (measurableSet_singleton (k + 1))
    have hpoint : (∫⁻ q in S k, H q ∂P) ≤
        ∫⁻ q in S k, (2 * Q q + 4 * R k q + 4 * C) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
        ae_restrict_mem hS] with q hg hq
      exact qfbOriginalBackwardResidualIntervalMaxSqENN_le_sharp_channel
        V hB q.1 start T k q.2 hg hq
    calc
      _ ≤ ∫⁻ q in S k, (2 * Q q + 4 * R k q + 4 * C) ∂P := hpoint
      _ = (∫⁻ q in S k, (2 * Q q + 4 * R k q) ∂P) + ∫⁻ _q in S k, 4 * C ∂P :=
        lintegral_add_left ((hQ.const_mul 2).add ((hR k).const_mul 4)) _
      _ = ((∫⁻ q in S k, 2 * Q q ∂P) + ∫⁻ q in S k, 4 * R k q ∂P) +
          4 * C * P (S k) := by
        rw [lintegral_add_left (hQ.const_mul 2), setLIntegral_const]
      _ = 2 * (∫⁻ q in S k, Q q ∂P) + 4 * (∫⁻ q in S k, R k q ∂P) +
          4 * C * P (S k) := by
        rw [lintegral_const_mul _ hQ, lintegral_const_mul _ (hR k)]
  have hPsum : (∑' k : ℕ, P (S k)) = P S0 := by
    have hdecomp := OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
      P N hN (fun _q => (1 : ℝ≥0∞))
    calc
      _ = ∑' k : ℕ, ∫⁻ _q in S k, (1 : ℝ≥0∞) ∂P := by
        apply tsum_congr
        intro k
        symm
        simp
      _ = ∫⁻ _q in S0, (1 : ℝ≥0∞) ∂P := hdecomp.symm
      _ = P S0 := by simp
  have hterminal : (∑' k : ℕ, ∫⁻ q in S k, Q q ∂P) ≤ A := by
    exact lintegral_originalTerminal_positive_le_stoppedBracket D U V hV hB start T
  have hBabs : ∀ i b, |V i b| ≤ B := by simpa only [Real.norm_eq_abs] using hB
  have hcompleted : (∑' k : ℕ, ∫⁻ q in S k, R k q ∂P) ≤ 4 * A := by
    calc
      _ ≤ ∫⁻ a, ENNReal.ofReal (4 * ∫ z, qfbBackwardTerminalBracket U V a 0
          (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
          ∂jointLaw D U :=
        lintegral_originalReversedCompletedMaxSqENN_positive_le_stoppedBracket
          D U V hV hBabs start T
      _ = 4 * A := by
        dsimp only [A]
        calc
          _ = ∫⁻ a, 4 * ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
              (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
              ∂jointLaw D U := by
            apply lintegral_congr
            intro a
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
          _ = _ := lintegral_const_mul' 4 _ (by simp)
  change (∫⁻ q in S0, H q ∂P) ≤ 18 * A + 4 * C * P S0
  calc
    _ = ∑' k : ℕ, ∫⁻ q in S k, H q ∂P :=
      OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        P N hN H
    _ ≤ ∑' k : ℕ, (2 * (∫⁻ q in S k, Q q ∂P) + 4 * (∫⁻ q in S k, R k q ∂P) +
        4 * C * P (S k)) := ENNReal.tsum_le_tsum hk
    _ = (∑' k : ℕ, 2 * (∫⁻ q in S k, Q q ∂P)) +
          (∑' k : ℕ, 4 * (∫⁻ q in S k, R k q ∂P)) +
        ∑' k : ℕ, 4 * C * P (S k) := by
      rw [ENNReal.summable.tsum_add ENNReal.summable,
        ENNReal.summable.tsum_add ENNReal.summable]
    _ = 2 * (∑' k : ℕ, ∫⁻ q in S k, Q q ∂P) +
          4 * (∑' k : ℕ, ∫⁻ q in S k, R k q ∂P) +
        4 * C * P S0 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      have hthird : (∑' k : ℕ, 4 * C * P (S k)) = 4 * C * P S0 := by
        calc
          _ = ∑' k : ℕ, 4 * (C * P (S k)) := tsum_congr fun k => by rw [mul_assoc]
          _ = 4 * (∑' k : ℕ, C * P (S k)) := ENNReal.tsum_mul_left
          _ = 4 * C * P S0 := by rw [ENNReal.tsum_mul_left, hPsum]; ring
      rw [hthird]
    _ ≤ 2 * A + 4 * (4 * A) + 4 * C * P S0 := by
      exact add_le_add (add_le_add (mul_le_mul_right hterminal 2)
        (mul_le_mul_right hcompleted 4)) le_rfl
    _ = 18 * A + 4 * C * P S0 := by ring

end

end SquareIce.Probability.OriginalBackwardAnnealedInterval


namespace SquareIce.Probability.OriginalBackwardAnnealedInterval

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
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalLeftLimitZeroStratum

/-- The original zero-count real-interval maximum is pure unfinished drift,
with its exact annealed zero-stratum probability factor. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_zeroCount_le
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0},
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) *
      (tiledAugmentedQuenchedLaw D U start
        {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let Z : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}
  let C := ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2)
  have hZ : MeasurableSet Z := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton 0)
  have hpoint : (∫⁻ q in Z, qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2 ∂P) ≤
      ∫⁻ _q in Z, C ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hZ] with q hq
    rw [qfbOriginalBackwardResidualIntervalMaxSqENN_of_count_zero V q.1 start T q.2 hq]
    apply ENNReal.ofReal_le_ofReal
    let d := qfbBackwardCompensator U V (jointTranslate U start q.1)
    have hd : ‖d‖ ≤ 4 * B := by
      have hBabs : ∀ i b, |V i b| ≤ B := by simpa only [Real.norm_eq_abs] using hB
      exact norm_qfbBackwardCompensator_le U V hBabs _
    have h4B : 0 ≤ 4 * B := (norm_nonneg d).trans hd
    have hdsq : d ^ 2 ≤ (4 * B) ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg d) h4B).2 hd
      simpa only [Real.norm_eq_abs, sq_abs] using h
    calc
      ((T : ℝ) * d) ^ 2 = (T : ℝ) ^ 2 * d ^ 2 := by ring
      _ ≤ (T : ℝ) ^ 2 * (4 * B) ^ 2 :=
        mul_le_mul_of_nonneg_left hdsq (sq_nonneg (T : ℝ))
      _ = (4 * B * (T : ℝ)) ^ 2 := by ring
  change (∫⁻ q in Z, qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2 ∂P) ≤ C * P Z
  calc
    _ ≤ ∫⁻ _q in Z, C ∂P := hpoint
    _ = C * P Z := setLIntegral_const Z C

/-- Complete original-law real-interval bound: positive and zero count strata
are reunited with total unfinished-drift coefficient `4 * (4BT)^2`. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_le
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q, qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    18 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) + 4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let Z : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let C := ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2)
  let A := ∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
    ∂jointLaw D U
  have hZ : MeasurableSet Z := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton 0)
  have hprob : P Z + P Zᶜ = 1 := (measure_add_measure_compl hZ).trans measure_univ
  have hzero : (∫⁻ q in Z, H q ∂P) ≤ C * P Z := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_zeroCount_le D U V hB start T
  have hpos : (∫⁻ q in Zᶜ, H q ∂P) ≤ 18 * A + 4 * C * P Zᶜ := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le D U V hV hB start T
  have hC4 : C ≤ 4 * C := by
    calc
      C = 1 * C := by rw [one_mul]
      _ ≤ 4 * C := by gcongr; norm_num
  change (∫⁻ q, H q ∂P) ≤ 18 * A + 4 * C
  calc
    _ = (∫⁻ q in Z, H q ∂P) + ∫⁻ q in Zᶜ, H q ∂P := (lintegral_add_compl H hZ).symm
    _ ≤ C * P Z + (18 * A + 4 * C * P Zᶜ) := add_le_add hzero hpos
    _ ≤ 4 * C * P Z + (18 * A + 4 * C * P Zᶜ) :=
      add_le_add (mul_le_mul_left hC4 (P Z)) le_rfl
    _ = 18 * A + 4 * C * (P Z + P Zᶜ) := by ring
    _ = 18 * A + 4 * C := by rw [hprob]; ring

end

end SquareIce.Probability.OriginalBackwardAnnealedInterval


namespace SquareIce.Probability.OriginalBackwardStoppedIntervalClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardAnnealedInterval

/-- Actual square-ice tiled-current consumer of the complete original backward
real-interval estimate. The bounded-current witness is constructed from the
native fixed-bond estimate; no current bound or martingale law is assumed. -/
theorem lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q, qfbOriginalBackwardResidualIntervalMaxSqENN
        (tiledArrowWeightedOriginCurrent G U ν hν P) q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    18 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    4 * ENNReal.ofReal ((4 * Classical.choose
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P) * (T : ℝ)) ^ 2) := by
  let B := Classical.choose (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  have hB : ∀ i b, ‖tiledArrowWeightedOriginCurrent G U ν hν P i b‖ ≤ B := by
    simpa only [Real.norm_eq_abs, B] using Classical.choose_spec
      (exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P)
  exact lintegral_originalBackwardResidualIntervalMaxSqENN_le D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start T

end

end SquareIce.Probability.OriginalBackwardStoppedIntervalClient
