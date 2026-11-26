/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalCorrectorMarkedVisibility

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Two-prefix visibility from consecutive corrector-marked states

The initial/terminal-count marks used for the first strict prefix do not, by
themselves, separate the two steps of a two-arrival prefix. This module adds
exactly the missing finite data: the second gap and the position--corrector
state after count one, in addition to the states after counts zero and two.
Consecutive state-minus-corrector differences recover the first and second raw
spatial jumps.

The observation is a measurable function of the native quenched clock/choice
space. On `goodRealTimeStratum s 2`, its zero/two-count projection is exactly
the old initial/terminal-count observation. No claim is made that any of the
new marks belongs to the old corrected-natural filtration. Reconstruction is
from the explicitly enlarged observation, with no null completion.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalTwoPrefixVisibility

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibility

/-- Two gaps and the corrected states/scalar correctors at counts zero, one,
and two. The product is right-associated: the three marks are respectively
`d.2.1`, `d.2.2.1`, and `d.2.2.2`. -/
abbrev TwoPrefixCorrectorData :=
  (ℝ × ℝ) × CorrectorStateMark × CorrectorStateMark × CorrectorStateMark

/-- The original joint corrected path together with the two-prefix marks. -/
abbrev TwoPrefixCorrectorMarkedPath (s : ℝ≥0) :=
  JointCorrectedPath s × TwoPrefixCorrectorData

/-- Position--corrector state after a specified skeleton count. -/
private def countCorrectorMark (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) : CorrectorStateMark :=
  ((fun i => continuousCorrectedState i F ω start C n),
    F.toFun (environmentSeen ω start C n))

/-- The explicit finite observation needed for the two strict prefixes. -/
def twoPrefixCorrectorData (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (z : QuenchedSpace) : TwoPrefixCorrectorData :=
  ((quenchedGap 0 z, quenchedGap 1 z),
    countCorrectorMark F ω start z.2 0,
    countCorrectorMark F ω start z.2 1,
    countCorrectorMark F ω start z.2 2)

/-- The full path-plus-marks observation. -/
def twoPrefixCorrectorMarkedPath (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) (z : QuenchedSpace) :
    TwoPrefixCorrectorMarkedPath s :=
  (jointCorrectedPastPath F ω start s z, twoPrefixCorrectorData F ω start z)

private lemma measurable_fixedState (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (n : ℕ) :
    Measurable (fun C : ℕ → Choice => fun i =>
      continuousCorrectedState i F ω start C n) := by
  apply measurable_pi_lambda
  intro i
  exact (((measurable_of_countable (fun x : Lattice => latticeCoordinate i x)).comp
    (measurable_displacement start n)).add
      (F.measurable.comp (measurable_environmentSeen ω start n)))

private lemma measurable_countCorrectorMark (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Measurable (fun z : QuenchedSpace => countCorrectorMark F ω start z.2 n) :=
  ((measurable_fixedState F ω start n).comp measurable_snd).prodMk
    (F.measurable.comp ((measurable_environmentSeen ω start n).comp measurable_snd))

/-- The finite sequence of gaps and marks is measurable on the native path. -/
theorem measurable_twoPrefixCorrectorData (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Measurable (twoPrefixCorrectorData F ω start) := by
  exact (measurable_quenchedGap 0).prodMk (measurable_quenchedGap 1) |>.prodMk
    ((measurable_countCorrectorMark F ω start 0).prodMk
      ((measurable_countCorrectorMark F ω start 1).prodMk
        (measurable_countCorrectorMark F ω start 2)))

/-- The enriched two-prefix observation is a measurable quenched-path map. -/
theorem measurable_twoPrefixCorrectorMarkedPath (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable (twoPrefixCorrectorMarkedPath F ω start s) :=
  (measurable_jointCorrectedPastPath F ω start s).prodMk
    (measurable_twoPrefixCorrectorData F ω start)

/-- The sigma algebra induced by the explicitly enlarged observation. -/
@[instance_reducible] noncomputable def twoPrefixCorrectorPastSigma
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    MeasurableSpace QuenchedSpace :=
  MeasurableSpace.comap (twoPrefixCorrectorMarkedPath F ω start s) inferInstance

lemma measurable_twoPrefixCorrectorMarkedPath_own (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable[twoPrefixCorrectorPastSigma F ω start s]
      (twoPrefixCorrectorMarkedPath F ω start s) :=
  Measurable.of_comap_le le_rfl

/-- Package the marks on either side of step `n` in the already introduced
one-jump format. The default for `n ≥ 1` is the second step; only `n < 2`
enters the two-prefix decoder. -/
def twoPrefixJumpData (d : TwoPrefixCorrectorData) (n : ℕ) : HorizonCorrectorData :=
  if n = 0 then (d.1.1, d.2.1, d.2.2.1)
  else (d.1.2, d.2.2.1, d.2.2.2)

lemma measurable_twoPrefixJumpData (n : ℕ) :
    Measurable (fun d : TwoPrefixCorrectorData => twoPrefixJumpData d n) := by
  by_cases hn : n = 0
  · subst n
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · simp only [twoPrefixJumpData, hn, ↓reduceIte]
    exact (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Raw spatial jump read from consecutive state-minus-corrector marks. -/
def rawTwoPrefixJumpObservation (d : TwoPrefixCorrectorData) (n : ℕ) : Axis → ℂ :=
  rawFirstJumpObservation (twoPrefixJumpData d n)

lemma measurable_rawTwoPrefixJumpObservation (n : ℕ) :
    Measurable (fun d : TwoPrefixCorrectorData => rawTwoPrefixJumpObservation d n) :=
  measurable_rawFirstJumpObservation.comp (measurable_twoPrefixJumpData n)

/-- The two observed gap coordinates. -/
def twoPrefixGapObservation (d : TwoPrefixCorrectorData) (n : ℕ) : ℝ :=
  (twoPrefixJumpData d n).1

lemma measurable_twoPrefixGapObservation (n : ℕ) :
    Measurable (fun d : TwoPrefixCorrectorData => twoPrefixGapObservation d n) :=
  measurable_fst.comp (measurable_twoPrefixJumpData n)

/-- Totalized inverse of the four directed unit jumps. -/
private def choiceOfTwoPrefixRawVector (v : Axis → ℂ) : Choice :=
  if v 0 = 1 then (0, true) else
    if v 0 = -1 then (0, false) else
      if v 1 = 1 then (1, true) else (1, false)

private lemma measurable_choiceOfTwoPrefixRawVector :
    Measurable choiceOfTwoPrefixRawVector := by
  unfold choiceOfTwoPrefixRawVector
  apply Measurable.ite (p := fun v : Axis → ℂ => v 0 = 1)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  · exact measurable_const
  · apply Measurable.ite (p := fun v : Axis → ℂ => v 0 = -1)
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
    · exact measurable_const
    · apply Measurable.ite (p := fun v : Axis → ℂ => v 1 = 1)
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
      · exact measurable_const
      · exact measurable_const

/-- The directed `n`-th choice read from the two surrounding marks. -/
def twoPrefixChoiceObservation (d : TwoPrefixCorrectorData) (n : ℕ) : Choice :=
  choiceOfTwoPrefixRawVector (rawTwoPrefixJumpObservation d n)

lemma measurable_twoPrefixChoiceObservation (n : ℕ) :
    Measurable (fun d : TwoPrefixCorrectorData => twoPrefixChoiceObservation d n) :=
  measurable_choiceOfTwoPrefixRawVector.comp (measurable_rawTwoPrefixJumpObservation n)

/-- Complete decoder of the strict two-arrival clock/choice prefix. -/
def twoPrefixPastObservation (d : TwoPrefixCorrectorData) : RealTimePastData 1 :=
  (fun j => twoPrefixGapObservation d j.1,
    fun j => twoPrefixChoiceObservation d j.1)

lemma measurable_twoPrefixPastObservation : Measurable twoPrefixPastObservation := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j => measurable_twoPrefixGapObservation j.1)
  · exact measurable_pi_lambda _ (fun j => measurable_twoPrefixChoiceObservation j.1)

/-- Forget the middle mark and the second gap, leaving the old
initial/terminal data format. -/
def terminalMarkProjection (d : TwoPrefixCorrectorData) : HorizonCorrectorData :=
  (d.1.1, d.2.1, d.2.2.2)

lemma measurable_terminalMarkProjection : Measurable terminalMarkProjection := by
  exact (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma realizedCount_eq_two_of_good {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 2) : ClockBridge.realizedCount z.1 s = 2 := by
  rw [realizedCount_eq_of_good z.1 hz.2,
    ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hz.2]
  exact goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1

/-- On a genuine good two-arrival stratum, forgetting the middle observation
recovers exactly the previous initial/terminal-count data. -/
theorem terminalMarkProjection_eq_horizonCorrectorData {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 2) :
    terminalMarkProjection (twoPrefixCorrectorData F ω start z) =
      horizonCorrectorData F ω start s z := by
  rw [horizonCorrectorData, realizedCount_eq_two_of_good hz]
  rfl

/-- The old terminal projection depends on two-step choices only through their
final displacement (the initial state and the two clock gaps being fixed). -/
theorem terminalMarkProjection_eq_of_displacement_two
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (g : RateTwoClockSpace) (C D : ℕ → Choice)
    (hdis : displacement start C 2 = displacement start D 2) :
    terminalMarkProjection (twoPrefixCorrectorData F ω start (g, C)) =
      terminalMarkProjection (twoPrefixCorrectorData F ω start (g, D)) := by
  have hwalk : walkState start C 2 = walkState start D 2 := by
    rw [walkState_eq_start_add_displacement, walkState_eq_start_add_displacement, hdis]
  simp only [terminalMarkProjection, twoPrefixCorrectorData, countCorrectorMark,
    continuousCorrectedState, hdis, environmentSeen, hwalk, displacement_zero,
    walkState_zero, DeterministicTime.quenchedGap]

/-- On the strict prefix, consecutive marks give the literal spatial jumps. -/
theorem rawTwoPrefixJumpObservation_eq_spatialJump (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {z : QuenchedSpace} {n : ℕ} (hn : n < 2) :
    rawTwoPrefixJumpObservation (twoPrefixCorrectorData F ω start z) n =
      fun i => latticeCoordinate i (spatialJump (z.2 n)) := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · funext i
    simp only [rawTwoPrefixJumpObservation, twoPrefixJumpData, ↓reduceIte,
      twoPrefixCorrectorData, rawFirstJumpObservation, countCorrectorMark,
      continuousCorrectedState, displacement_succ, displacement_zero, zero_add,
      latticeCoordinate_add, latticeCoordinate_zero]
    ring
  · funext i
    simp only [rawTwoPrefixJumpObservation, twoPrefixJumpData, Nat.one_ne_zero,
      ↓reduceIte, twoPrefixCorrectorData, rawFirstJumpObservation, countCorrectorMark,
      continuousCorrectedState, displacement_succ, displacement_zero, zero_add,
      latticeCoordinate_add, latticeCoordinate_zero]
    ring

/-- Hence the decoder recovers both directed choices. -/
theorem twoPrefixChoiceObservation_eq_choice (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {z : QuenchedSpace} {n : ℕ} (hn : n < 2) :
    twoPrefixChoiceObservation (twoPrefixCorrectorData F ω start z) n = z.2 n := by
  unfold twoPrefixChoiceObservation choiceOfTwoPrefixRawVector
  rw [rawTwoPrefixJumpObservation_eq_spatialJump F ω start hn]
  rcases z.2 n with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [spatialJump, latticeCoordinate, InfiniteVolume.step]

/-- Both observed gaps are the actual quenched gaps. -/
theorem twoPrefixGapObservation_eq_gap (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : QuenchedSpace) {n : ℕ} (hn : n < 2) :
    twoPrefixGapObservation (twoPrefixCorrectorData F ω start z) n = quenchedGap n z := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl <;> rfl

/-- **Two-prefix reconstruction from consecutive corrector-marked states.**
The hypothesis says precisely when all three fixed-count states have occurred
by the observation horizon; no AE exceptional set or null completion is used. -/
theorem twoPrefixPastObservation_eq_realTimePast {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (_hz : z ∈ goodRealTimeStratum s 2) :
    twoPrefixPastObservation (twoPrefixCorrectorData F ω start z) = realTimePast 1 z := by
  apply Prod.ext
  · funext j
    have hj : j.1 < 2 := Finset.mem_range.mp j.2
    simpa [twoPrefixPastObservation, realTimePast, SquareIce.PoissonRestart.gapPrefix,
      DeterministicTime.quenchedGap] using
      twoPrefixGapObservation_eq_gap F ω start z hj
  · funext j
    have hj : j.1 < 2 := (Finset.mem_Iic.mp j.2).trans_lt (by norm_num)
    simpa [twoPrefixPastObservation, realTimePast] using
      twoPrefixChoiceObservation_eq_choice F ω start hj

/-- Reconstruction from the entire original-path-plus-two-prefix observation. -/
theorem twoPrefixCorrectorMarkedPath_pastObservation_eq_realTimePast {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 2) :
    twoPrefixPastObservation (twoPrefixCorrectorMarkedPath F ω start s z).2 =
      realTimePast 1 z :=
  twoPrefixPastObservation_eq_realTimePast F ω start hz

end

end SquareIce.FullPlaneWalk.CorrectedNaturalTwoPrefixVisibility
