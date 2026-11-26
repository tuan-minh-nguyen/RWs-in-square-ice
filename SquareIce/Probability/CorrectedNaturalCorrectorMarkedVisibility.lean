/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalJointPrefixVisibility

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# First-prefix visibility from a corrector-marked state observation

The joint corrected path alone need not determine the first strict prefix. This
module enriches it with data from the actual position--corrector state: the
initial state and corrector, the state and corrector at the realized terminal
count, and the first arrival gap. On the good one-arrival stratum the terminal
count is one. Subtracting the corrector from the state therefore reveals the
actual first spatial jump, and a finite decoder recovers the directed choice.

All observation maps and decoders are measurable on their displayed product
spaces. Reconstruction is pointwise on `goodRealTimeStratum s 1`; no null
completion, AE exceptional set, or global arbitrary-prefix reconstruction is
asserted. This is a different observation from the old joint corrected-natural
past, not a repair of that past by an invisible choice bit.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibility

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility

/-- A position--corrector state in both axes, paired with its scalar corrector. -/
abbrev CorrectorStateMark := (Axis → ℂ) × ℂ

/-- Initial and terminal state marks, together with the first physical gap. -/
abbrev HorizonCorrectorData := ℝ × CorrectorStateMark × CorrectorStateMark

/-- The original joint corrected path with the additional state/corrector marks. -/
abbrev CorrectorMarkedPath (s : ℝ≥0) := JointCorrectedPath s × HorizonCorrectorData

/-- The actual initial and terminal-count position--corrector state observation. -/
def horizonCorrectorData (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : HorizonCorrectorData :=
  (quenchedGap 0 z,
    ((fun i => continuousCorrectedState i F ω start z.2 0),
      F.toFun (environmentSeen ω start z.2 0)),
    ((fun i => continuousCorrectedState i F ω start z.2
        (ClockBridge.realizedCount z.1 s)),
      F.toFun (environmentSeen ω start z.2 (ClockBridge.realizedCount z.1 s))))

/-- The measurable enriched observation used for first-prefix reconstruction. -/
def correctorMarkedPath (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : CorrectorMarkedPath s :=
  (jointCorrectedPastPath F ω start s z, horizonCorrectorData F ω start s z)

private lemma measurable_fixedState (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (n : ℕ) :
    Measurable (fun C : ℕ → Choice => fun i =>
      continuousCorrectedState i F ω start C n) := by
  apply measurable_pi_lambda
  intro i
  exact (((measurable_of_countable (fun x : Lattice => latticeCoordinate i x)).comp
    (measurable_displacement start n)).add
      (F.measurable.comp (measurable_environmentSeen ω start n)))

private lemma measurable_terminalState (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) :
    Measurable (fun z : QuenchedSpace => fun i =>
      continuousCorrectedState i F ω start z.2 (ClockBridge.realizedCount z.1 s)) := by
  have hn : Measurable (fun z : QuenchedSpace => (ClockBridge.realizedCount z.1 s, z.2)) :=
    ((measurable_realizedCount s).comp measurable_fst).prodMk measurable_snd
  apply measurable_pi_lambda
  intro i
  exact (((measurable_of_countable (fun x : Lattice => latticeCoordinate i x)).comp
    ((measurable_subordinatedDisplacement start).comp hn)).add
      (F.measurable.comp ((measurable_subordinatedEnvironment ω start).comp hn)))

/-- Ambient measurability of the actual state/corrector marks. -/
theorem measurable_horizonCorrectorData (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : Measurable (horizonCorrectorData F ω start s) := by
  have hn : Measurable (fun z : QuenchedSpace => (ClockBridge.realizedCount z.1 s, z.2)) :=
    ((measurable_realizedCount s).comp measurable_fst).prodMk measurable_snd
  exact (measurable_quenchedGap 0).prodMk
    (((measurable_fixedState F ω start 0).comp measurable_snd).prodMk
      (F.measurable.comp ((measurable_environmentSeen ω start 0).comp measurable_snd)) |>.prodMk
      ((measurable_terminalState F ω start s).prodMk
        (F.measurable.comp ((measurable_subordinatedEnvironment ω start).comp hn))))

/-- The enlarged observation is a measurable function of the quenched path. -/
theorem measurable_correctorMarkedPath (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) : Measurable (correctorMarkedPath F ω start s) :=
  (measurable_jointCorrectedPastPath F ω start s).prodMk
    (measurable_horizonCorrectorData F ω start s)

/-- The sigma-algebra generated by the explicitly enlarged observation. -/
@[instance_reducible] noncomputable def correctorMarkedPastSigma
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    MeasurableSpace QuenchedSpace :=
  MeasurableSpace.comap (correctorMarkedPath F ω start s) inferInstance

lemma measurable_correctorMarkedPath_own (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (s : ℝ≥0) :
    Measurable[correctorMarkedPastSigma F ω start s] (correctorMarkedPath F ω start s) :=
  Measurable.of_comap_le le_rfl

/-- Raw displacement read by subtracting both observed corrector values. -/
def rawFirstJumpObservation (d : HorizonCorrectorData) : Axis → ℂ := fun i =>
  (d.2.2.1 i - d.2.2.2) - (d.2.1.1 i - d.2.1.2)

/-- Totalized inverse of the four directed unit jumps. -/
private def choiceOfRawVector (v : Axis → ℂ) : Choice :=
  if v 0 = 1 then (0, true) else
    if v 0 = -1 then (0, false) else
      if v 1 = 1 then (1, true) else (1, false)

/-- The first directed choice visible in the state/corrector difference. -/
def firstJumpChoiceObservation (d : HorizonCorrectorData) : Choice :=
  choiceOfRawVector (rawFirstJumpObservation d)

/-- The first strict clock/choice prefix read from the enlarged observation. -/
def firstJumpPastObservation (d : HorizonCorrectorData) : RealTimePastData 0 :=
  (fun _ => d.1, fun _ => firstJumpChoiceObservation d)

private lemma measurable_choiceOfRawVector : Measurable choiceOfRawVector := by
  unfold choiceOfRawVector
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

lemma measurable_rawFirstJumpObservation : Measurable rawFirstJumpObservation := by
  unfold rawFirstJumpObservation
  fun_prop

lemma measurable_firstJumpChoiceObservation : Measurable firstJumpChoiceObservation :=
  measurable_choiceOfRawVector.comp measurable_rawFirstJumpObservation

lemma measurable_firstJumpPastObservation : Measurable firstJumpPastObservation := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun _ => measurable_fst)
  · exact measurable_pi_lambda _ (fun _ => measurable_firstJumpChoiceObservation)

private lemma realizedCount_eq_one_of_good {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) : ClockBridge.realizedCount z.1 s = 1 := by
  rw [realizedCount_eq_of_good z.1 hz.2,
    ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hz.2]
  exact goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1

/-- On the good one-arrival stratum, the state-minus-corrector observation is
exactly the actual first directed raw jump. -/
theorem rawFirstJumpObservation_eq_spatialJump {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    rawFirstJumpObservation (horizonCorrectorData F ω start s z) =
      fun i => latticeCoordinate i (spatialJump (z.2 0)) := by
  have hcount := realizedCount_eq_one_of_good hz
  funext i
  simp only [rawFirstJumpObservation, horizonCorrectorData, hcount,
    continuousCorrectedState, displacement_succ, displacement_zero,
    zero_add, latticeCoordinate_zero]
  ring

/-- The enriched observation recovers the actual first directed choice. -/
theorem firstJumpChoiceObservation_eq_choice {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    firstJumpChoiceObservation (horizonCorrectorData F ω start s z) = z.2 0 := by
  unfold firstJumpChoiceObservation choiceOfRawVector
  rw [rawFirstJumpObservation_eq_spatialJump F ω start hz]
  rcases z.2 0 with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [spatialJump, latticeCoordinate, InfiniteVolume.step]

/-- **Corrector-marked first-prefix reconstruction.** No AE completion is used. -/
theorem firstJumpPastObservation_eq_realTimePast {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    firstJumpPastObservation (horizonCorrectorData F ω start s z) = realTimePast 0 z := by
  apply Prod.ext
  · funext j
    have hj0 : j.1 = 0 := by
      have hj := Finset.mem_range.mp j.2
      omega
    have hj : j = ⟨0, by simp⟩ := Subtype.ext hj0
    subst j
    rfl
  · funext j
    have hj0 : j.1 = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp j.2)
    have hj : j = ⟨0, by simp⟩ := Subtype.ext hj0
    subst j
    exact firstJumpChoiceObservation_eq_choice F ω start hz

/-- Reconstruction from the entire original-path-plus-mark observation. -/
theorem correctorMarkedPath_firstJumpPastObservation_eq_realTimePast {s : ℝ≥0}
    (F : BoundedObservable) (ω : Environment) (start : Lattice) {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    firstJumpPastObservation (correctorMarkedPath F ω start s z).2 = realTimePast 0 z :=
  firstJumpPastObservation_eq_realTimePast F ω start hz

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibility
