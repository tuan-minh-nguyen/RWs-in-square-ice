/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ForwardRealIntervalMaximal
import SquareIce.Probability.TiledCorrectorBackwardResidualAdjoint

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Real-interval maximal control of the backward adjoint residual

Deterministic arrow reversal identifies the adjoint residual with the forward
residual on the reversed augmented state. This module transports the forward
uncountable real-interval estimate through that identity. The right side uses
the literal backward cumulative bracket from `O2ActualBracketMaximal`, stopped
at the first arrival after the horizon; the explicit unfinished-drift term is
retained. No identification with the joint law of the original reflected
backward path is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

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
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Analysis.O2ForwardRealIntervalMaximal

/-- A backward completed innovation is the forward completed innovation after
reversing the arrows and transporting the current. -/
theorem qfbBackwardRawInnovation_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    qfbBackwardRawInnovation U V a start z k =
      qfbRawCompletedInnovation (qfbReverseCurrent V) (qfbJointReverse a) start z k := by
  unfold qfbBackwardRawInnovation qfbRawCompletedInnovation
  rw [qfbBackwardCompletedInnovation_eq_jump_sub,
    ← qfbJointReverse_tiledSkeletonState U a start z.2 k,
    qfbSignedJump_reverseCurrent_reverse,
    qfbForwardCompensator_reverseCurrent_reverse]

/-- Pathwise transport of the entire backward completed-arrival process. -/
theorem qfbBackwardRawProcess_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ)
    (z : QuenchedSpace) :
    qfbBackwardRawProcess U V a start N z =
      qfbRawCompletedProcess (qfbReverseCurrent V) (qfbJointReverse a) start N z := by
  unfold qfbBackwardRawProcess qfbRawCompletedProcess
  apply Finset.sum_congr rfl
  intro k _hk
  exact qfbBackwardRawInnovation_eq_reverse V a start z k

/-- The initial backward bracket energy agrees with the forward initial energy
on the reversed state, including its unconditional holding-time average. -/
theorem qfbBackwardInitialSecondMoment_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbBackwardInitialSecondMoment U V a start =
      qfbInitialSecondMoment (qfbReverseCurrent V) (qfbJointReverse a) start := by
  calc
    qfbBackwardInitialSecondMoment U V a start =
        qfbBackwardBracketDensity U V (jointTranslate U start a) / 2 :=
      qfbBackwardInitialSecondMoment_eq_half U V a start
    _ = qfbForwardBracketDensity U (qfbReverseCurrent V)
        (jointTranslate U start (qfbJointReverse a)) / 2 := by
      rw [← qfbJointReverse_jointTranslate U start a,
        qfbForwardBracketDensity_reverseCurrent_reverse]
    _ = qfbInitialSecondMoment (qfbReverseCurrent V) (qfbJointReverse a) start :=
      (qfbInitialSecondMoment_eq_half (qfbReverseCurrent V) (qfbJointReverse a) start).symm

/-- Every backward completed-bracket density, including the separate initial
energy, is the corresponding forward density after arrow reversal. -/
theorem qfbBackwardCompletedBracketDensity_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ)
    (z : QuenchedSpace) :
    qfbBackwardCompletedBracketDensity U V a start N z =
      qfbCompletedBracketDensity (qfbReverseCurrent V) (qfbJointReverse a) start N z := by
  cases N with
  | zero => exact qfbBackwardInitialSecondMoment_eq_reverse V a start
  | succ k =>
      simp only [qfbBackwardCompletedBracketDensity, qfbCompletedBracketDensity,
        qfbNextBracketDensity, qfbPrefixState, prefixState, tiledSkeletonState]
      rw [← qfbJointReverse_jointTranslate U
        (walkState start (prefixChoices (completedJumpPrefix k z).2) (k + 1)) a,
        qfbForwardBracketDensity_reverseCurrent_reverse]

/-- Pathwise transport of the literal backward cumulative bracket. -/
theorem qfbBackwardCumulativeBracket_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ)
    (z : QuenchedSpace) :
    qfbBackwardCumulativeBracket U V a start N z =
      qfbCumulativeBracket (qfbReverseCurrent V) (qfbJointReverse a) start N z := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [qfbBackwardCumulativeBracket_succ, qfbCumulativeBracket_succ, ih,
        qfbBackwardCompletedBracketDensity_eq_reverse]

/-- The backward completed bracket stopped at an arbitrary completed-arrival
stopping time. -/
def qfbBackwardTerminalBracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) : QuenchedSpace → ℝ :=
  stoppedValue (qfbBackwardCumulativeBracket U V a start) τ

/-- The stopped backward bracket is exactly the forward terminal bracket after
arrow reversal. -/
theorem qfbBackwardTerminalBracket_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (z : QuenchedSpace) :
    qfbBackwardTerminalBracket U V a start τ z =
      qfbTerminalBracket (qfbReverseCurrent V) (qfbJointReverse a) start τ z := by
  unfold qfbBackwardTerminalBracket qfbTerminalBracket stoppedValue
  rw [qfbBackwardCumulativeBracket_eq_reverse]

/-- The literal unfinished backward holding drift on the adjoint path. -/
def qfbBackwardUnfinishedDrift (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  ((t : ℝ) - (realizedJumpClock z.1).holdingStart
      ((realizedJumpClock z.1).count (t : ℝ))) *
    qfbBackwardCompensator U V (tiledSkeletonState U a start z.2
      ((realizedJumpClock z.1).count (t : ℝ)))

/-- The unfinished backward drift is the forward unfinished drift after arrow
reversal; no terminal straddle is discarded. -/
theorem qfbBackwardUnfinishedDrift_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0)
    (z : QuenchedSpace) :
    qfbBackwardUnfinishedDrift U V a start t z =
      qfbForwardUnfinishedDrift (qfbReverseCurrent V) (qfbJointReverse a) start t z := by
  unfold qfbBackwardUnfinishedDrift qfbForwardUnfinishedDrift
  rw [← qfbJointReverse_tiledSkeletonState U a start z.2,
    qfbForwardCompensator_reverseCurrent_reverse]

/-- Exact adjoint residual/completed/unfinished identity on every good path.
Both process and unfinished drift are the literal backward objects. -/
theorem qfbAdjointResidual_eq_backwardRaw_sub_unfinishedDrift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ≥0)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    qfbAdjointResidual U V a start (t : ℝ) z =
      qfbBackwardRawProcess U V a start
          ((realizedJumpClock z.1).count (t : ℝ)) z -
        qfbBackwardUnfinishedDrift U V a start t z := by
  rw [← qfbForwardResidual_reverseCurrent_reverse U V a start (t : ℝ) z,
    qfbForwardResidual_eq_raw_sub_unfinishedDrift
      (qfbReverseCurrent V) (qfbJointReverse a) start t z hg,
    ← qfbBackwardRawProcess_eq_reverse,
    ← qfbBackwardUnfinishedDrift_eq_reverse]
  rfl

/-- The adjoint residual is right-continuous at every nonnegative real time on
every path, giving one common path version for all grid and interval limits. -/
theorem continuousWithinAt_qfbAdjointResidual_Ioi {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    (t : ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 => qfbAdjointResidual U V a start (u : ℝ) z)
      (Set.Ioi t) t := by
  simpa only [qfbForwardResidual_reverseCurrent_reverse] using
    (continuousWithinAt_qfbForwardResidual_Ioi
      (qfbReverseCurrent V) (qfbJointReverse a) start z t)

/-- Squared running supremum of the literal adjoint residual over every real
time in `[0,T]`. -/
def qfbAdjointResidualIntervalMaxSqENN (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t ≤ T, ENNReal.ofReal ‖qfbAdjointResidual U V a start (t : ℝ) z‖ ^ 2

/-- The uncountable adjoint interval maximum is transported pathwise from the
forward interval maximum. -/
theorem qfbAdjointResidualIntervalMaxSqENN_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    qfbAdjointResidualIntervalMaxSqENN U V a start T z =
      qfbForwardResidualIntervalMaxSqENN
        (qfbReverseCurrent V) (qfbJointReverse a) start T z := by
  unfold qfbAdjointResidualIntervalMaxSqENN qfbForwardResidualIntervalMaxSqENN
  apply iSup_congr
  intro t
  apply iSup_congr
  intro _ht
  rw [qfbForwardResidual_reverseCurrent_reverse]

/-- Real-valued squared adjoint residual maximum over the literal real
interval. -/
def qfbAdjointResidualIntervalMaxSq (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ :=
  (qfbAdjointResidualIntervalMaxSqENN U V a start T z).toReal

/-- Real-valued pathwise transport of the interval maximum. -/
theorem qfbAdjointResidualIntervalMaxSq_eq_reverse {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    qfbAdjointResidualIntervalMaxSq U V a start T z =
      qfbForwardResidualIntervalMaxSq
        (qfbReverseCurrent V) (qfbJointReverse a) start T z := by
  unfold qfbAdjointResidualIntervalMaxSq qfbForwardResidualIntervalMaxSq
  rw [qfbAdjointResidualIntervalMaxSqENN_eq_reverse]

/-- The real interval maximum is the conditionally complete supremum of the
literal squared adjoint residual norms. -/
theorem qfbAdjointResidualIntervalMaxSq_eq_iSup {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    qfbAdjointResidualIntervalMaxSq U V a start T z =
      ⨆ t ≤ T, ‖qfbAdjointResidual U V a start (t : ℝ) z‖ ^ 2 := by
  rw [qfbAdjointResidualIntervalMaxSq_eq_reverse,
    qfbForwardResidualIntervalMaxSq_eq_iSup]
  simp only [qfbForwardResidual_reverseCurrent_reverse]

/-- Measurability of the adjoint interval maximum follows by transport, rather
than by assuming measurability of an uncountable supremum. -/
lemma measurable_qfbAdjointResidualIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Measurable (qfbAdjointResidualIntervalMaxSqENN U V a start T) := by
  have hrev : Measurable (qfbJointReverse (U := U)) :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd
  have hW : ∀ i, Measurable (qfbReverseCurrent V i) := fun i => (hV i).comp hrev
  have heq : qfbAdjointResidualIntervalMaxSqENN U V a start T =
      qfbForwardResidualIntervalMaxSqENN
        (qfbReverseCurrent V) (qfbJointReverse a) start T := by
    funext z
    exact qfbAdjointResidualIntervalMaxSqENN_eq_reverse V a start T z
  rw [heq]
  exact measurable_qfbForwardResidualIntervalMaxSqENN
    (qfbReverseCurrent V) hW (qfbJointReverse a) start T

/-- Measurability of the real-valued adjoint interval maximum. -/
lemma measurable_qfbAdjointResidualIntervalMaxSq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i))
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Measurable (qfbAdjointResidualIntervalMaxSq U V a start T) :=
  (measurable_qfbAdjointResidualIntervalMaxSqENN V hV a start T).ennreal_toReal

/-- **Uncountable real-interval maximal `L²` bound for the actual backward
adjoint residual.** Its bracket is the literal backward completed bracket;
the unfinished-drift budget `2 * (4*B*T)^2` is unchanged. -/
theorem integrable_and_integral_qfbAdjointResidualIntervalMaxSq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    Integrable (qfbAdjointResidualIntervalMaxSq U V a start T)
      (qfbAdjointClockSkeletonLaw U a start) ∧
    (∫ z, qfbAdjointResidualIntervalMaxSq U V a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
      8 * (∫ z, qfbBackwardTerminalBracket U V a start
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) +
      2 * (4 * B * (T : ℝ)) ^ 2 := by
  have hrev : Measurable (qfbJointReverse (U := U)) :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd
  have hWm : ∀ i, Measurable (qfbReverseCurrent V i) := fun i => (hV i).comp hrev
  have hWB : ∀ i b, ‖qfbReverseCurrent V i b‖ ≤ B := by
    intro i b
    exact hB i (qfbJointReverse b)
  have h := integrable_and_integral_qfbForwardResidualIntervalMaxSq_le
    (qfbReverseCurrent V) hWm hWB (qfbJointReverse a) start T
  have hlaw : dynkinQuenchedClockSkeletonLaw (qfbJointReverse a).1 start =
      qfbAdjointClockSkeletonLaw U a start := by
    simpa only [qfbJointReverse] using
      (qfbAdjointClockSkeletonLaw_eq_dynkin_reverse U a start).symm
  rw [hlaw] at h
  have hmax : qfbAdjointResidualIntervalMaxSq U V a start T =
      qfbForwardResidualIntervalMaxSq
        (qfbReverseCurrent V) (qfbJointReverse a) start T := by
    funext z
    exact qfbAdjointResidualIntervalMaxSq_eq_reverse V a start T z
  rw [hmax]
  simpa only [qfbBackwardTerminalBracket_eq_reverse] using h

/-- `ENNReal` form of the same uncountable interval maximal bound. -/
theorem lintegral_qfbAdjointResidualIntervalMaxSqENN_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbAdjointResidualIntervalMaxSqENN U V a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbBackwardTerminalBracket U V a start
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) +
      2 * (4 * B * (T : ℝ)) ^ 2) := by
  have hrev : Measurable (qfbJointReverse (U := U)) :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd
  have hWm : ∀ i, Measurable (qfbReverseCurrent V i) := fun i => (hV i).comp hrev
  have hWB : ∀ i b, ‖qfbReverseCurrent V i b‖ ≤ B := by
    intro i b
    exact hB i (qfbJointReverse b)
  have h := lintegral_qfbForwardResidualIntervalMaxSq_le
    (qfbReverseCurrent V) hWm hWB (qfbJointReverse a) start T
  have hlaw : dynkinQuenchedClockSkeletonLaw (qfbJointReverse a).1 start =
      qfbAdjointClockSkeletonLaw U a start := by
    simpa only [qfbJointReverse] using
      (qfbAdjointClockSkeletonLaw_eq_dynkin_reverse U a start).symm
  rw [hlaw] at h
  simpa only [qfbAdjointResidualIntervalMaxSqENN_eq_reverse,
    qfbBackwardTerminalBracket_eq_reverse] using h

end

end SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
