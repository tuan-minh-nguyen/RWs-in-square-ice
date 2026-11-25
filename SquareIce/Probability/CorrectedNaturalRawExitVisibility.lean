/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The bounded-exit path argument and its corrected-natural reconstruction are new.
-/
import SquareIce.Probability.RawWalkFirstExitRealTime
import SquareIce.Probability.JointCorrectedNaturalMartingale

set_option maxHeartbeats 800000

/-!
# Raw real-time exit visible in a reconstructing corrected natural path

A full two-axis corrected path need not determine the raw walk.  This file
isolates the exact extra pathwise facts which do give such a reconstruction:
the corrector value is zero on every visited state and the continuous drift is
a deterministic function of the axis alone.  Under those hypotheses, bounded
raw-exit events are measurable in the literal joint corrected natural past.

The proof uses the current value for an exit exactly at the observation time,
and rational values strictly before it for every earlier jump.  The regular
clock fallback and the no-exit/top branch need no special probability input.
No analogous assertion is made for a general nonzero corrector.
-/

open Filter Function MeasurableSpace MeasureTheory Preorder Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- The two pathwise inputs which make the raw displacement visible in the
corrected path.  Neither input mentions exits or stopping times. -/
def ZeroCorrectorConstantDriftReconstruction
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ) : Prop :=
  (∀ C n, F.toFun (environmentSeen ω start C n) = 0) ∧
    (∀ C n i, continuousCorrectedDrift i F ω start C n = v i)

/-- Under the reconstruction inputs, each corrected coordinate differs from
its literal raw displacement only by the deterministic drift integral. -/
theorem continuousCorrectedProcess_eq_rawDisplacement_sub_drift
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    (clock : JumpClock) (i : Axis) (C : ℕ → Choice) (t : ℝ) :
    continuousCorrectedProcess clock i F ω start C t =
      latticeCoordinate i (displacement start C (clock.count t)) - (t : ℂ) * v i := by
  unfold continuousCorrectedProcess continuousCorrectedState
  rw [h.1 C 0, h.1 C (clock.count t)]
  simp only [sub_zero]
  have hint : (fun s => continuousCorrectedDrift i F ω start C (clock.count s)) =
      fun _ => v i := by
    funext s
    exact h.2 C (clock.count s) i
  rw [hint]
  simp

/-- Embedded displacement reconstructed from the two corrected path values at
one bounded observation time.  The addition puts back the deterministic
negative drift in the displayed corrected-process formula. -/
noncomputable def reconstructedPastDisplacement
    (v : Axis → ℂ) {s : ℝ≥0} (p : Axis → Set.Iic s → ℂ)
    (u : Set.Iic s) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2
    ((p 0 u + (u.1 : ℂ) * v 0).re,
      (p 1 u + (u.1 : ℂ) * v 1).re)

/-- The reconstruction operation on the actual joint corrected past returns
the native embedded raw displacement at the same deterministic time. -/
theorem reconstructedPastDisplacement_jointCorrectedPastPath
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    (s : ℝ≥0) (z : QuenchedSpace) (u : Set.Iic s) :
    reconstructedPastDisplacement v (jointCorrectedPastPath F ω start s z) u =
      SquareIce.euclideanEmbed
        (displacement start z.2 (ClockBridge.realizedCount z.1 u.1)) := by
  have h0 := continuousCorrectedProcess_eq_rawDisplacement_sub_drift
    F ω start v h (realizedJumpClock z.1) 0 z.2 (u.1 : ℝ)
  have h1 := continuousCorrectedProcess_eq_rawDisplacement_sub_drift
    F ω start v h (realizedJumpClock z.1) 1 z.2 (u.1 : ℝ)
  rw [WithLp.ext_iff]
  change ((jointCorrectedPastPath F ω start s z 0 u + (u.1 : ℂ) * v 0).re,
      (jointCorrectedPastPath F ω start s z 1 u + (u.1 : ℂ) * v 1).re) =
    ((↑(displacement start z.2 (ClockBridge.realizedCount z.1 u.1)).1 : ℝ),
      (↑(displacement start z.2 (ClockBridge.realizedCount z.1 u.1)).2 : ℝ))
  simp only [jointCorrectedPastPath]
  change continuousCorrectedProcess (realizedJumpClock z.1)
      0 F ω start z.2 (u.1 : ℝ) = _ at h0
  change continuousCorrectedProcess (realizedJumpClock z.1)
      1 F ω start z.2 (u.1 : ℝ) = _ at h1
  rw [h0, h1]
  simp [latticeCoordinate, ClockBridge.realizedCount]

/-- At each fixed bounded observation, the reconstructed displacement is
measurable from the literal joint corrected natural past. -/
theorem stronglyMeasurable_reconstructedPastDisplacement_joint
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ) (s : ℝ≥0) (u : Set.Iic s) :
    StronglyMeasurable[jointCorrectedNaturalFiltration F ω start s]
      (fun z => reconstructedPastDisplacement v
        (jointCorrectedPastPath F ω start s z) u) := by
  have hp : Measurable[jointCorrectedNaturalFiltration F ω start s]
      (jointCorrectedPastPath F ω start s) :=
    measurable_jointCorrectedPastPath_own F ω start s
  have heval (i : Axis) : Measurable[jointCorrectedNaturalFiltration F ω start s]
      (fun z => jointCorrectedPastPath F ω start s z i u) :=
    (show Measurable (fun p : Axis → Set.Iic s → ℂ => p i u) from
      (measurable_pi_apply u).comp (measurable_pi_apply i)).comp hp
  change StronglyMeasurable[jointCorrectedNaturalFiltration F ω start s]
    (fun z => WithLp.toLp 2
      ((jointCorrectedPastPath F ω start s z 0 u + (u.1 : ℂ) * v 0).re,
        (jointCorrectedPastPath F ω start s z 1 u + (u.1 : ℂ) * v 1).re))
  apply Measurable.stronglyMeasurable
  apply (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp
  apply Measurable.prodMk
  · exact Complex.measurable_re.comp ((heval 0).add measurable_const)
  · exact Complex.measurable_re.comp ((heval 1).add measurable_const)

/-- A raw path is outside the given radius at one deterministic realized
clock observation. -/
private def rawOutsideAt (a : ℝ) (start : Lattice)
    (u : ℝ≥0) (z : QuenchedSpace) : Prop :=
  a ≤ ‖SquareIce.euclideanEmbed
    (displacement start z.2 (ClockBridge.realizedCount z.1 u))‖

/-- Bounded exit on a subordinated jump path is visible from its current value
and countably many earlier rational values.  This includes initial exits,
regular-clock fallback paths and an exit exactly at the right endpoint. -/
private theorem mem_realizedRawExitEvent_iff_current_or_rat
    (a : ℝ) (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) :
    z ∈ realizedRawExitEvent a start t ↔
      rawOutsideAt a start t z ∨
        ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < (t : ℝ) ∧
          rawOutsideAt a start (Real.toNNReal (q : ℝ)) z := by
  constructor
  · rintro ⟨k, hk, hkt⟩
    have hout := ((rawFirstExit_eq_coe_iff a start z.2 k).1 hk).1
    by_cases hk0 : k = 0
    · left
      subst k
      have ha : a ≤ 0 := by
        simpa [rawOutsideAt, displacement_zero, SquareIce.euclideanEmbed_zero] using hout
      exact ha.trans (norm_nonneg _)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      let c := realizedJumpClock z.1
      have hclock : c.jumpTime n ≤ (t : ℝ) := by
        apply c.jumpTime_le_of_lt_count
        change n < ClockBridge.realizedCount z.1 t
        omega
      have hu0 : 0 ≤ c.jumpTime n :=
        c.first_pos.le.trans (c.strictMono.monotone (Nat.zero_le n))
      by_cases hut : c.jumpTime n = (t : ℝ)
      · left
        have hcount : ClockBridge.realizedCount z.1 t = n + 1 := by
          change c.count (t : ℝ) = n + 1
          apply (c.count_eq_succ_iff (t : ℝ) n).2
          refine ⟨hclock, ?_⟩
          rw [← hut]
          exact c.strictMono (Nat.lt_succ_self n)
        change a ≤ ‖SquareIce.euclideanEmbed
          (displacement start z.2 (ClockBridge.realizedCount z.1 t))‖
        rwa [hcount]
      · right
        have hlt : c.jumpTime n < (t : ℝ) := lt_of_le_of_ne hclock hut
        have hmin : c.jumpTime n < min (t : ℝ) (c.jumpTime (n + 1)) :=
          lt_min hlt (c.strictMono (Nat.lt_succ_self n))
        obtain ⟨q, huq, hq⟩ := exists_rat_btwn hmin
        have hqt : (q : ℝ) < (t : ℝ) := hq.trans_le (min_le_left _ _)
        have hqnext : (q : ℝ) < c.jumpTime (n + 1) := hq.trans_le (min_le_right _ _)
        have hq0 : 0 ≤ (q : ℝ) := hu0.trans huq.le
        refine ⟨q, hq0, hqt, ?_⟩
        have hcount : ClockBridge.realizedCount z.1 (Real.toNNReal (q : ℝ)) = n + 1 := by
          change c.count ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = n + 1
          rw [Real.coe_toNNReal _ hq0]
          exact (c.count_eq_succ_iff _ _).2 ⟨huq.le, hqnext⟩
        change a ≤ ‖SquareIce.euclideanEmbed (displacement start z.2
          (ClockBridge.realizedCount z.1 (Real.toNNReal (q : ℝ))))‖
        rwa [hcount]
  · rintro (hnow | ⟨q, hq0, hqt, hq⟩)
    · rw [mem_realizedRawExitEvent_iff]
      exact ⟨ClockBridge.realizedCount z.1 t, le_rfl, hnow⟩
    · have hqle : Real.toNNReal (q : ℝ) ≤ t :=
        Real.toNNReal_le_iff_le_coe.mpr hqt.le
      apply realizedRawExitEvent_mono a start hqle
      rw [mem_realizedRawExitEvent_iff]
      exact ⟨ClockBridge.realizedCount z.1 (Real.toNNReal (q : ℝ)), le_rfl, hq⟩

/-- Any outside-at-`u` event, for `u` bounded by the natural-path horizon,
is measurable from the reconstructing joint corrected past. -/
private theorem measurableSet_rawOutsideAt_joint
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ) (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    (a : ℝ) (t : ℝ≥0) (u : Set.Iic t) :
    MeasurableSet[jointCorrectedNaturalFiltration F ω start t]
      {z | rawOutsideAt a start u.1 z} := by
  have heq : {z | rawOutsideAt a start u.1 z} = {z |
      a ≤ ‖reconstructedPastDisplacement v
        (jointCorrectedPastPath F ω start t z) u‖} := by
    ext z
    change a ≤ ‖SquareIce.euclideanEmbed
      (displacement start z.2 (ClockBridge.realizedCount z.1 u.1))‖ ↔
        a ≤ ‖reconstructedPastDisplacement v
          (jointCorrectedPastPath F ω start t z) u‖
    rw [reconstructedPastDisplacement_jointCorrectedPastPath F ω start v h]
  rw [heq]
  exact measurableSet_le measurable_const
    (measurable_norm.comp
      (stronglyMeasurable_reconstructedPastDisplacement_joint
        F ω start v t u).measurable)

/-- **Bounded raw-exit events are visible in a reconstructing joint corrected
natural past.**  Reconstruction concerns every visited state and every clock,
including fallback; it is not an assertion that the event is already
measurable or that the raw exit is already a stopping time. -/
theorem measurableSet_realizedRawExitEvent_jointCorrectedNatural_of_reconstruction
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (v : Axis → ℂ) (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    (a : ℝ) (t : ℝ≥0) :
    MeasurableSet[jointCorrectedNaturalFiltration F ω start t]
      (realizedRawExitEvent a start t) := by
  have hset : realizedRawExitEvent a start t =
      {z | rawOutsideAt a start t z} ∪
        ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q : ℝ) ∧ (q : ℝ) < (t : ℝ)),
          {z | rawOutsideAt a start (Real.toNNReal (q : ℝ)) z} := by
    ext z
    rw [mem_realizedRawExitEvent_iff_current_or_rat]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro (hnow | ⟨q, hq0, hqt, hq⟩)
      · exact Or.inl hnow
      · exact Or.inr ⟨q, ⟨hq0, hqt⟩, hq⟩
    · rintro (hnow | ⟨q, ⟨hq0, hqt⟩, hq⟩)
      · exact Or.inl hnow
      · exact Or.inr ⟨q, hq0, hqt, hq⟩
  rw [hset]
  apply MeasurableSet.union
  · exact measurableSet_rawOutsideAt_joint F ω start v h a t ⟨t, Set.mem_Iic.mpr le_rfl⟩
  · apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro hq
    exact measurableSet_rawOutsideAt_joint F ω start v h a t
      ⟨Real.toNNReal (q : ℝ), Real.toNNReal_le_iff_le_coe.mpr hq.2.le⟩

/-- The literal realized raw first exit is a stopping time for the literal
joint corrected natural filtration whenever the two-axis path satisfies the
explicit zero-corrector/constant-drift reconstruction.  Positive radius keeps
the exact Wave 85 time-fibre equivalence; no finite-hitting input is used. -/
theorem isStoppingTime_rawFirstExitRealTime_jointCorrectedNatural_of_reconstruction
    {a : ℝ} (ha : 0 < a) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v) :
    IsStoppingTime (jointCorrectedNaturalFiltration F ω start)
      (rawFirstExitRealTime a start) := by
  intro t
  rw [show {z : QuenchedSpace | rawFirstExitRealTime a start z ≤ (t : WithTop ℝ≥0)} =
      realizedRawExitEvent a start t by
    ext z
    exact rawFirstExitRealTime_le_iff_mem_realizedRawExitEvent ha start z t]
  exact measurableSet_realizedRawExitEvent_jointCorrectedNatural_of_reconstruction
    F ω start v h a t

/-- The deterministic cap remains optional on the same literal joint natural
filtration, without changing an uncapped no-exit value. -/
theorem isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
    {a : ℝ} (ha : 0 < a) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v) (T : ℝ≥0) :
    IsStoppingTime (jointCorrectedNaturalFiltration F ω start)
      (fun z => min (rawFirstExitRealTime a start z) (T : WithTop ℝ≥0)) :=
  (isStoppingTime_rawFirstExitRealTime_jointCorrectedNatural_of_reconstruction
    ha F ω start v h).min_const T

end

end SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility
