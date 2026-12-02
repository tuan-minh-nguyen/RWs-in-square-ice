/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualCurrentMoments
import SquareIce.Analysis.O2ActualBracketMaximal
import SquareIce.Probability.OriginalBackwardPositiveCountReversedCell

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Sharp completed-arrival control through the actual reverse filtration

On a positive-count horizon, reversed age zero is precisely the original
arrival left limit.  We express the associated completed-arrival residual on
the common finite clock/state/choice data and transport its running maximum
through the exact annealed reversal law.  The adjoint completed-jump Doob
estimate is applied on the full adjoint trajectory before restriction, so no
claim is made that the conditioned count stratum is itself a martingale law.

This is an annealed reverse-filtration estimate.  It is not the still-open
quenched `hpositive`, the real-interval `hback`, or an O3 completion theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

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

/-- The completed-arrival residual on the common finite reversed data.
Only the first `r` genuine reversed durations enter; no terminal age is added. -/
def qfbFiniteCompletedResidualOnPrefix {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) (r : ℕ) : ℝ :=
  (∑ j : Fin (k + 1), if j.1 < r then
      qfbSignedJump V (w.2.1 j.castSucc) (w.2.2 j) else 0) -
    ∑ j : Fin (k + 1), if j.1 < r then
      w.1.1 j * qfbBackwardCompensator U V (w.2.1 j.castSucc) else 0

/-- Squared running maximum through reversed completed arrival `k + 1`. -/
def qfbFiniteCompletedMaxSq {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) : ℝ :=
  (partialSups (fun r => ‖qfbFiniteCompletedResidualOnPrefix V w r‖) (k + 1)) ^ 2

/-- `ENNReal` form used by the exact count-stratum transport theorem. -/
def qfbFiniteCompletedMaxSqENN {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) : ℝ≥0∞ :=
  ENNReal.ofReal (qfbFiniteCompletedMaxSq V w)

/-- The literal original terminal-anchored reversed completed-arrival maximum. -/
def qfbOriginalReversedCompletedMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (start : Lattice) (k : ℕ) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  qfbFiniteCompletedMaxSqENN V
    (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
      ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
        fun j => qfbReverseChoices (k + 1) q.2.2 j.1))

theorem measurable_qfbFiniteCompletedResidualOnPrefix {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (r : ℕ) :
    Measurable (qfbFiniteCompletedResidualOnPrefix (k := k) V · r) := by
  apply Measurable.sub
  · apply Finset.measurable_sum
    intro j _hj
    by_cases hjr : j.1 < r
    · simp only [hjr, ↓reduceIte]
      have hm : Measurable (fun w : ClockPrefix k ×
          ((Fin (k + 2) → Environment × GridOffset U) × (Fin (k + 1) → Choice)) =>
          (w.2.1 j.castSucc, w.2.2 j)) :=
        ((measurable_pi_apply j.castSucc).comp
          (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
      exact (measurable_qfbSignedJump_uncurried V hV).comp hm
    · simp only [hjr, ↓reduceIte, measurable_const]
  · apply Finset.measurable_sum
    intro j _hj
    by_cases hjr : j.1 < r
    · simp only [hjr, ↓reduceIte]
      exact ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).mul
        ((measurable_qfbBackwardCompensator V hV).comp
          ((measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_snd)))
    · simp only [hjr, ↓reduceIte, measurable_const]

theorem measurable_qfbFiniteCompletedMaxSq {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbFiniteCompletedMaxSq (k := k) V) := by
  unfold qfbFiniteCompletedMaxSq
  apply Measurable.pow_const
  rw [show (fun w => partialSups (fun r =>
      ‖qfbFiniteCompletedResidualOnPrefix V w r‖) (k + 1)) = fun w =>
      (Finset.range (k + 1 + 1)).sup' Finset.nonempty_range_add_one
        (fun r => ‖qfbFiniteCompletedResidualOnPrefix V w r‖) by
    funext w
    exact partialSups_eq_sup'_range _ _]
  exact Finset.measurable_range_sup''
    (fun r _hr => (measurable_qfbFiniteCompletedResidualOnPrefix V hV r).norm)

theorem measurable_qfbFiniteCompletedMaxSqENN {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbFiniteCompletedMaxSqENN (k := k) V) :=
  (measurable_qfbFiniteCompletedMaxSq V hV).ennreal_ofReal

/-- On the unchanged adjoint trajectory, the finite completed residual is the
literal backward raw process. -/
theorem qfbFiniteCompletedResidualOnPrefix_adjoint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k r : ℕ)
    (hr : r ≤ k + 1) (z : QuenchedSpace) :
    qfbFiniteCompletedResidualOnPrefix V
      (qfbFiniteClockPathChoiceData U a start k z) r =
    qfbBackwardRawProcess U V a start r z := by
  rw [qfbBackwardRawProcess_eq_jumpSum_sub]
  unfold qfbFiniteCompletedResidualOnPrefix qfbFiniteClockPathChoiceData
    qfbFinitePathChoiceMark qfbFiniteStatePath rateTwoClockPrefix
  dsimp only
  simp only [Fin.val_castSucc]
  rw [sum_fin_lt_eq_sum_range
      (fun n => qfbSignedJump V (tiledSkeletonState U a start z.2 n) (z.2 n))
      (k + 1) r hr,
    sum_fin_lt_eq_sum_range
      (fun n => z.1 n * qfbBackwardCompensator U V
        (tiledSkeletonState U a start z.2 n)) (k + 1) r hr]
  rfl

/-- Consequently the finite completed maximum is exactly the adjoint raw
running maximum, with no countable-grid or real-interval replacement. -/
theorem qfbFiniteCompletedMaxSq_adjoint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (z : QuenchedSpace) :
    qfbFiniteCompletedMaxSq V (qfbFiniteClockPathChoiceData U a start k z) =
      (partialSups (fun r z => ‖qfbBackwardRawProcess U V a start r z‖)
        (k + 1) z) ^ 2 := by
  unfold qfbFiniteCompletedMaxSq
  congr 1
  rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range,
    Finset.sup'_apply]
  change (Finset.range (k + 1 + 1)).sup' Finset.nonempty_range_add_one
      (fun r => ‖qfbFiniteCompletedResidualOnPrefix V
        (qfbFiniteClockPathChoiceData U a start k z) r‖) =
    (Finset.range (k + 1 + 1)).sup' Finset.nonempty_range_add_one
      (fun r => ‖qfbBackwardRawProcess U V a start r z‖)
  refine Finset.sup'_congr (α := ℝ) (s := Finset.range (k + 1 + 1))
    (f := fun r => ‖qfbFiniteCompletedResidualOnPrefix V
      (qfbFiniteClockPathChoiceData U a start k z) r‖)
    (g := fun r => ‖qfbBackwardRawProcess U V a start r z‖)
    Finset.nonempty_range_add_one rfl ?_
  intro r hr
  rw [qfbFiniteCompletedResidualOnPrefix_adjoint V a start k r
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) z]

/-- The finite running maximum inherits square integrability from every
completed-arrival value. -/
theorem memLp_partialSups_qfbBackwardRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    MemLp (fun z => partialSups (fun r z =>
      ‖qfbBackwardRawProcess U V a start r z‖) N z) 2
      (qfbAdjointClockSkeletonLaw U a start) := by
  let R : QuenchedSpace → ℝ := partialSups (fun r z =>
    ‖qfbBackwardRawProcess U V a start r z‖) N
  change MemLp R 2 (qfbAdjointClockSkeletonLaw U a start)
  dsimp only [R]
  rw [partialSups_apply]
  refine Finset.sup'_induction _ _
    (p := fun g : QuenchedSpace → ℝ =>
      MemLp g 2 (qfbAdjointClockSkeletonLaw U a start))
    (fun _ ha _ hb => ha.sup hb) ?_
  intro r _hr
  exact (memLp_qfbBackwardRawProcess U V hV hB a start r).norm

/-- `ENNReal` form of the sharp completed-arrival Doob/bracket estimate on
one unchanged adjoint fibre. -/
theorem lintegral_adjointCompletedMaxSqENN_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫⁻ z, ENNReal.ofReal ((partialSups (fun r z =>
        ‖qfbBackwardRawProcess U V a start r z‖) N z) ^ 2)
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ENNReal.ofReal (4 * ∫ z, qfbBackwardCumulativeBracket U V a start N z
      ∂qfbAdjointClockSkeletonLaw U a start) := by
  have hmax := memLp_partialSups_qfbBackwardRawProcess V hV hB a start N
  have hint : Integrable (fun z => (partialSups (fun r z =>
      ‖qfbBackwardRawProcess U V a start r z‖) N z) ^ 2)
      (qfbAdjointClockSkeletonLaw U a start) := hmax.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (integral_sq_partialSups_qfbBackwardRawProcess_le_four_bracket
      U V hV hB a start N)

/-- Exact annealed positive-count transport of the reversed completed-arrival
maximum, followed by the full-fibre adjoint Doob estimate.  The right side
retains the literal fixed-horizon backward cumulative bracket on every
adjoint fibre; no arbitrary adjoint substitution is made at any original jump. -/
theorem lintegral_originalReversedCompletedMaxSqENN_count_succ_le
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i a, |V i a| ≤ B)
    (start : Lattice) (k : ℕ) (T : ℝ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      qfbOriginalReversedCompletedMaxSqENN V start k T q
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (4 * ∫ z,
      qfbBackwardCumulativeBracket U V a 0 (k + 1) z
      ∂qfbAdjointClockSkeletonLaw U a 0) ∂jointLaw D U := by
  let H := qfbFiniteCompletedMaxSqENN (k := k) V
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
        qfbOriginalReversedCompletedMaxSqENN V start k T q
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
          H (qfbFiniteClockPathChoiceData U a 0 k z)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_restrict_original_eq_adjoint_of_pointwise
        D U start k T _ H (measurable_qfbFiniteCompletedMaxSqENN V hV)
      intro q _hg _hcount
      rfl
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        ENNReal.ofReal ((partialSups (fun r z =>
          ‖qfbBackwardRawProcess U V a 0 r z‖) (k + 1) z) ^ 2)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      apply lintegral_congr_ae
      filter_upwards [] with z
      unfold H qfbFiniteCompletedMaxSqENN
      rw [qfbFiniteCompletedMaxSq_adjoint]
    _ ≤ ∫⁻ a, ∫⁻ z, ENNReal.ofReal ((partialSups (fun r z =>
          ‖qfbBackwardRawProcess U V a 0 r z‖) (k + 1) z) ^ 2)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      apply lintegral_mono
      intro a
      exact lintegral_adjointCompletedMaxSqENN_le V hV hB a 0 (k + 1)

/-- The genuine reversed clock coordinates are exactly the finite holding
durations used by `qfbFiniteAdjointCellResidualOnReverse`. -/
theorem reverseClockPrefix_apply_eq_qfbReversedFiniteHoldingTime
    (T : ℝ) (g : RateTwoClockSpace) (k : ℕ) (j : Fin (k + 1)) :
    (reverseClockPrefix T (rateTwoClockPrefix k g)).1 j =
      qfbReversedFiniteHoldingTime (k + 1)
        (qfbOriginalHorizonDuration T g k) j.1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [qfbReversedFiniteHoldingTime, qfbOriginalHorizonDuration_last]
  · have hidx : (i.rev.succ : ℕ) = k + 1 - (i.succ : ℕ) := by
      simp only [Fin.val_rev, Fin.val_succ]
      omega
    have hlt : k + 1 - (i.succ : ℕ) < k + 1 := by
      simp only [Fin.val_succ]
      omega
    have hj : (i.succ : ℕ) ≠ 0 := by simp
    rw [reverseClockPrefix_middle]
    simp only [qfbReversedFiniteHoldingTime, hj, ↓reduceIte, rateTwoClockPrefix]
    rw [qfbOriginalHorizonDuration_of_lt T g hlt]
    change g (i.rev.succ : ℕ) = g (k + 1 - (i.succ : ℕ))
    rw [hidx]

/--At reversed age zero, the common-prefix residual is literally the existing
terminal-anchored reversed-cell residual.  This is the original-arrival
left-limit convention, not a new compensated process. -/
theorem qfbFiniteCompletedResidualOnPrefix_eq_reverseCell {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice)
    (T : ℝ) (g : RateTwoClockSpace) (k r : ℕ) (hr : r ≤ k + 1) :
    qfbFiniteCompletedResidualOnPrefix V
      (reverseClockPrefix T (rateTwoClockPrefix k g),
        ((qfbFiniteStatePath U a start C (k + 1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k + 1) C j.1)) r =
    qfbFiniteAdjointCellResidualOnReverse V a start C
      (qfbOriginalHorizonDuration T g k) (k + 1) r 0 := by
  rw [← qfbFiniteStatePath_reverse U a start C (k + 1)]
  unfold qfbFiniteCompletedResidualOnPrefix qfbFiniteAdjointCellResidualOnReverse
  simp only [zero_mul, sub_zero]
  simp_rw [reverseClockPrefix_apply_eq_qfbReversedFiniteHoldingTime]
  unfold qfbFiniteStatePath qfbSignedJumpSum
  simp only [Fin.val_castSucc]
  rw [sum_fin_lt_eq_sum_range
      (fun n => qfbSignedJump V
        (tiledSkeletonState U (tiledSkeletonState U a start C (k + 1)) 0
          (qfbReverseChoices (k + 1) C) n) (qfbReverseChoices (k + 1) C n))
      (k + 1) r hr,
    sum_fin_lt_eq_sum_range
      (fun n => qfbReversedFiniteHoldingTime (k + 1)
        (qfbOriginalHorizonDuration T g k) n * qfbBackwardCompensator U V
        (tiledSkeletonState U (tiledSkeletonState U a start C (k + 1)) 0
          (qfbReverseChoices (k + 1) C) n)) (k + 1) r hr]

/-- Maximum of the original backward residual at the end of every original
holding cell.  At an interior arrival the age `d n` is the original left
limit; at the horizon it is the literal terminal residual. -/
def qfbOriginalBackwardArrivalLeftLimitMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ) (k : ℕ) (z : QuenchedSpace) : ℝ :=
  (partialSups (fun n => ‖qfbFiniteBackwardCellResidual V a start z.2
    (qfbOriginalHorizonDuration T z.1 k) n
      (qfbOriginalHorizonDuration T z.1 k n)‖) (k + 1)) ^ 2

/-- Direct original-path consumer: every original arrival left limit is the
terminal residual minus a reversed age-zero residual. -/
theorem qfbOriginalBackwardArrivalLeftLimitMaxSq_le_terminal_add_reversed
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ) (k : ℕ) (z : QuenchedSpace) :
    qfbOriginalBackwardArrivalLeftLimitMaxSq V a start T k z ≤
      2 * ‖qfbFiniteBackwardCellResidual V a start z.2
        (qfbOriginalHorizonDuration T z.1 k) (k + 1)
          (qfbOriginalHorizonDuration T z.1 k (k + 1))‖ ^ 2 +
      2 * qfbFiniteCompletedMaxSq V
        (reverseClockPrefix T (rateTwoClockPrefix k z.1),
          ((qfbFiniteStatePath U a start z.2 (k + 1)) ∘ Fin.rev,
            fun j => qfbReverseChoices (k + 1) z.2 j.1)) := by
  let d := qfbOriginalHorizonDuration T z.1 k
  let terminal := qfbFiniteBackwardCellResidual V a start z.2 d (k + 1) (d (k + 1))
  let reversed : ℕ → ℝ := fun r => qfbFiniteAdjointCellResidualOnReverse
    V a start z.2 d (k + 1) r 0
  let R : ℝ := partialSups (fun r => ‖reversed r‖) (k + 1)
  have hR0 : 0 ≤ R := (norm_nonneg (reversed 0)).trans
    (le_partialSups_of_le (fun r => ‖reversed r‖) (Nat.zero_le (k + 1)))
  have hleft : partialSups (fun n => ‖qfbFiniteBackwardCellResidual
      V a start z.2 d n (d n)‖) (k + 1) ≤ ‖terminal‖ + R := by
    apply partialSups_le
    intro n hn
    have hid := qfbFiniteBackwardCellResidual_eq_terminal_sub_adjoint
      V a start z.2 d (N := k + 1) (n := n) (r := k + 1 - n)
      (by omega) (d n)
    have hrev : ‖reversed (k + 1 - n)‖ ≤ R :=
      le_partialSups_of_le (fun r => ‖reversed r‖) (by omega)
    calc
      ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ =
          ‖terminal - reversed (k + 1 - n)‖ := by
        dsimp only [terminal, reversed]
        rw [sub_self] at hid
        exact congrArg norm hid
      _ ≤ ‖terminal‖ + ‖reversed (k + 1 - n)‖ := norm_sub_le _ _
      _ ≤ ‖terminal‖ + R := add_le_add le_rfl hrev
  have hsq : (partialSups (fun n => ‖qfbFiniteBackwardCellResidual
      V a start z.2 d n (d n)‖) (k + 1)) ^ 2 ≤ (‖terminal‖ + R) ^ 2 :=
    (sq_le_sq₀ ((norm_nonneg _).trans (le_partialSups_of_le
      (fun n => ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖)
      (Nat.zero_le (k + 1)))) (add_nonneg (norm_nonneg _) hR0)).2 hleft
  have hcommon : qfbFiniteCompletedMaxSq V
      (reverseClockPrefix T (rateTwoClockPrefix k z.1),
        ((qfbFiniteStatePath U a start z.2 (k + 1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k + 1) z.2 j.1)) = R ^ 2 := by
    unfold qfbFiniteCompletedMaxSq R reversed
    congr 1
    rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range]
    refine Finset.sup'_congr (α := ℝ) (s := Finset.range (k + 1 + 1))
      (f := fun r => ‖qfbFiniteCompletedResidualOnPrefix V
        (reverseClockPrefix T (rateTwoClockPrefix k z.1),
          ((qfbFiniteStatePath U a start z.2 (k + 1)) ∘ Fin.rev,
            fun j => qfbReverseChoices (k + 1) z.2 j.1)) r‖)
      (g := fun r => ‖qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration T z.1 k) (k + 1) r 0‖)
      Finset.nonempty_range_add_one rfl ?_
    intro r hr
    rw [qfbFiniteCompletedResidualOnPrefix_eq_reverseCell V a start z.2 T z.1 k r
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  change (partialSups (fun n => ‖qfbFiniteBackwardCellResidual
    V a start z.2 d n (d n)‖) (k + 1)) ^ 2 ≤ 2 * ‖terminal‖ ^ 2 +
      2 * qfbFiniteCompletedMaxSq V _
  rw [hcommon]
  nlinarith [sq_nonneg (‖terminal‖ - R)]

end

end SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
