/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedPhysicalCadlag

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# The real-time arrival count is not an arrival-index stopping time

The full observed-arrival filtration records residual gaps strictly before the
current arrival index and observed lattice states through that index. Thus its
zero stage sees no residual gap and only the initial state. Nevertheless, for
positive real time `t`, the event `observedFullArrivalCount t = 0` depends on
whether the first residual gap is at most `t`.

Two constant-gap paths make this precise. Gaps `t` and `t+1` have exactly the
same zero-stage observation, while their counts at `t` are respectively one
and zero. Consequently the literal real-time count, coerced to `WithTop ℕ`,
is not a stopping time for the arrival-indexed filtration. This is a precise
negative test of the optional-stopping shortcut; it does not contradict the
valid optional-sampling theorem at the first arrival after a fixed time, whose
index has the necessary shift.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.StoppingObstruction

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ArrivalCount

/-- Residual-gap coordinates visible at arrival index `t`. -/
abbrev ObservedFullClockPrefix (t : ℕ) := {j : ℕ // j < t}

/-- Observed-state coordinates visible at arrival index `t`. -/
abbrev ObservedFullStatePrefix (t : ℕ) := {j : ℕ // j ≤ t}

/-- The full observed pre-arrival history at index `t`. -/
abbrev ObservedFullPrefix (t : ℕ) :=
  (ObservedFullClockPrefix t → ℝ) × (ObservedFullStatePrefix t → Lattice)

/-- Restrict a common full observation to its pre-arrival history. -/
def observedFullPrefix (t : ℕ) : ObservedFullSegment → ObservedFullPrefix t :=
  fun z ↦ (fun i ↦ z.1 i.1, fun i ↦ z.2 i.1)

lemma measurable_observedFullPrefix (t : ℕ) : Measurable (observedFullPrefix t) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply i.1).comp measurable_fst)
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply i.1).comp measurable_snd)

/-- Enlarge a pre-arrival observation along an arrival-index inequality. -/
def observedFullPrefixRestrict {s t : ℕ} (hst : s ≤ t) :
    ObservedFullPrefix t → ObservedFullPrefix s :=
  fun p ↦
    (fun i ↦ p.1 ⟨i.1, lt_of_lt_of_le i.2 hst⟩,
      fun i ↦ p.2 ⟨i.1, le_trans i.2 hst⟩)

lemma measurable_observedFullPrefixRestrict {s t : ℕ} (hst : s ≤ t) :
    Measurable (observedFullPrefixRestrict hst) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply
        (⟨i.1, lt_of_lt_of_le i.2 hst⟩ : ObservedFullClockPrefix t)).comp measurable_fst)
  · exact measurable_pi_lambda _ (fun i ↦
      (measurable_pi_apply
        (⟨i.1, le_trans i.2 hst⟩ : ObservedFullStatePrefix t)).comp measurable_snd)

/-- Full pre-arrival restrictions compose exactly. -/
theorem observedFullPrefixRestrict_comp {s t : ℕ} (hst : s ≤ t) :
    observedFullPrefixRestrict hst ∘ observedFullPrefix t = observedFullPrefix s := by
  funext z
  apply Prod.ext <;> funext i <;> rfl

/-- The full observed-arrival sigma algebra at an arrival index. -/
@[instance_reducible] def observedFullSigma (t : ℕ) :
    MeasurableSpace ObservedFullSegment :=
  MeasurableSpace.comap (observedFullPrefix t) inferInstance

lemma observedFullSigma_le (t : ℕ) :
    observedFullSigma t ≤ (inferInstance : MeasurableSpace ObservedFullSegment) :=
  (measurable_observedFullPrefix t).comap_le

lemma observedFullSigma_mono {s t : ℕ} (hst : s ≤ t) :
    observedFullSigma s ≤ observedFullSigma t := by
  apply MeasurableSpace.comap_le_comap_of_eq_comp (f := observedFullPrefix t)
    (observedFullPrefixRestrict hst) (measurable_observedFullPrefixRestrict hst)
  exact observedFullPrefixRestrict_comp hst

/-- The natural filtration of the common full clock/observed-state carrier. -/
def observedFullFiltration : Filtration ℕ
    (inferInstance : MeasurableSpace ObservedFullSegment) where
  seq := observedFullSigma
  mono' _ _ h := observedFullSigma_mono h
  le' := observedFullSigma_le

/-- A positive constant-gap path with arbitrary fixed observed spatial labels. -/
def observedCounterexampleSegment (r : ℝ) : ObservedFullSegment :=
  ((fun _ ↦ r), fun _ ↦ (0 : Lattice))

/-- Every positive constant-gap counterexample path is nonexploding. -/
theorem goodPath_observedCounterexampleSegment {r : ℝ} (hr : 0 < r) :
    ArrivalCount.GoodPath observedFullGap (observedCounterexampleSegment r) := by
  apply goodPath_observedFullSegment_of_clock (fun _ : ℕ ↦ r) (fun _ : ℕ ↦ (0 : Lattice))
  apply ClockBridge.goodPathOfGoodRateTwoGaps
  exact {
    positive := fun _ ↦ hr
    unbounded := fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
      have hnr : t < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      refine ⟨n, ?_⟩
      simp only [SquareIce.FullPlaneWalk.arrivalTime, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      push_cast
      nlinarith }

/-- Positive-indexed arrival times on a constant-gap path. -/
theorem observedFullArrivalTime_observedCounterexampleSegment (r : ℝ) (n : ℕ) :
    observedFullArrivalTime n (observedCounterexampleSegment r) = (n : ℝ) * r := by
  simp [observedFullArrivalTime, ArrivalCount.arrivalTime, observedFullGap,
    observedCounterexampleSegment, nsmul_eq_mul]

/-- At time `t`, the path with every gap equal to `t` has one arrival. -/
theorem observedFullArrivalCount_counterexample_self {t : ℝ} (ht : 0 < t) :
    observedFullArrivalCount t (observedCounterexampleSegment t) = 1 := by
  change ArrivalCount.arrivalNCard observedFullGap t (observedCounterexampleSegment t) = 1
  rw [ArrivalCount.arrivalNCard_eq_succ_iff observedFullGap _
    (goodPath_observedCounterexampleSegment ht) t 0]
  constructor
  · change observedFullArrivalTime (0 + 1) (observedCounterexampleSegment t) ≤ t
    rw [observedFullArrivalTime_observedCounterexampleSegment]
    norm_num
  · change t < observedFullArrivalTime (0 + 2) (observedCounterexampleSegment t)
    rw [observedFullArrivalTime_observedCounterexampleSegment]
    norm_num
    nlinarith

/-- At time `t`, the path with every gap equal to `t+1` has no arrival. -/
theorem observedFullArrivalCount_counterexample_add_one {t : ℝ} (ht : 0 < t) :
    observedFullArrivalCount t (observedCounterexampleSegment (t + 1)) = 0 := by
  change ArrivalCount.arrivalNCard observedFullGap t (observedCounterexampleSegment (t + 1)) = 0
  rw [ArrivalCount.arrivalNCard_eq_zero_iff observedFullGap _
    (goodPath_observedCounterexampleSegment (by linarith : 0 < t + 1))]
  change t < observedFullArrivalTime 1 (observedCounterexampleSegment (t + 1))
  rw [observedFullArrivalTime_observedCounterexampleSegment]
  norm_num

/-- The two counterexample paths are identical at the zero observed stage. -/
theorem observedFullPrefix_zero_counterexample (t : ℝ) :
    observedFullPrefix 0 (observedCounterexampleSegment t) =
      observedFullPrefix 0 (observedCounterexampleSegment (t + 1)) := by
  apply Prod.ext
  · funext i
    exact (Nat.not_lt_zero i.1 i.2).elim
  · funext i
    have hi : i.1 = 0 := Nat.eq_zero_of_le_zero i.2
    rw [show i = ⟨0, Nat.le_refl 0⟩ from Subtype.ext hi]
    rfl

/-- The finite canonical zero-stage observations of the two paths also agree
at every finite cutoff. -/
theorem observedPrefix_zero_observedFullRestrict_counterexample (n : ℕ) (t : ℝ) :
    observedPrefix (n := n) 0
        (observedFullRestrict n (observedCounterexampleSegment t)) =
      observedPrefix (n := n) 0
        (observedFullRestrict n (observedCounterexampleSegment (t + 1))) := by
  apply Prod.ext
  · funext i
    exact (Nat.not_lt_zero i.1.1 i.2).elim
  · funext i
    have hi : i.1.1 = 0 := Nat.eq_zero_of_le_zero i.2
    have he : i = ⟨⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩, Nat.le_refl 0⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact hi
    rw [he]
    rfl

/-- Pulling back any finite canonical zero-stage observed sigma algebra still
cannot decide the positive-time zero-arrival event. -/
theorem not_measurableSet_observedFullArrivalCount_eq_zero_finite_zero (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ¬ MeasurableSet[MeasurableSpace.comap (observedFullRestrict n)
      (observedFiniteSigma n 0)]
      {z : ObservedFullSegment | observedFullArrivalCount t z = 0} := by
  intro hm
  obtain ⟨B, hB, hpreB⟩ := MeasurableSpace.measurableSet_comap.mp hm
  obtain ⟨C, hC, hpreC⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let fast := observedCounterexampleSegment t
  let slow := observedCounterexampleSegment (t + 1)
  have hmem : (observedFullArrivalCount t fast = 0 ↔
      observedFullArrivalCount t slow = 0) := by
    change (fast ∈ {z : ObservedFullSegment | observedFullArrivalCount t z = 0} ↔
      slow ∈ {z : ObservedFullSegment | observedFullArrivalCount t z = 0})
    rw [← hpreB, ← hpreC]
    change observedPrefix (n := n) 0 (observedFullRestrict n fast) ∈ C ↔
      observedPrefix (n := n) 0 (observedFullRestrict n slow) ∈ C
    rw [show observedPrefix (n := n) 0 (observedFullRestrict n fast) =
      observedPrefix (n := n) 0 (observedFullRestrict n slow) from
        observedPrefix_zero_observedFullRestrict_counterexample n t]
  rw [show observedFullArrivalCount t fast = 1 from
      observedFullArrivalCount_counterexample_self ht,
    show observedFullArrivalCount t slow = 0 from
      observedFullArrivalCount_counterexample_add_one ht] at hmem
  norm_num at hmem

/-- Before any residual gap is visible, it is impossible to decide whether
some residual arrival has occurred by positive real time `t`. -/
theorem not_measurableSet_observedFullArrivalCount_eq_zero {t : ℝ} (ht : 0 < t) :
    ¬ MeasurableSet[observedFullSigma 0]
      {z : ObservedFullSegment | observedFullArrivalCount t z = 0} := by
  intro hm
  obtain ⟨B, hB, hpre⟩ := MeasurableSpace.measurableSet_comap.mp hm
  let fast := observedCounterexampleSegment t
  let slow := observedCounterexampleSegment (t + 1)
  have hmem : (observedFullArrivalCount t fast = 0 ↔
      observedFullArrivalCount t slow = 0) := by
    change (fast ∈ {z : ObservedFullSegment | observedFullArrivalCount t z = 0} ↔
      slow ∈ {z : ObservedFullSegment | observedFullArrivalCount t z = 0})
    rw [← hpre]
    change observedFullPrefix 0 fast ∈ B ↔ observedFullPrefix 0 slow ∈ B
    rw [show observedFullPrefix 0 fast = observedFullPrefix 0 slow from
      observedFullPrefix_zero_counterexample t]
  rw [show observedFullArrivalCount t fast = 1 from
      observedFullArrivalCount_counterexample_self ht,
    show observedFullArrivalCount t slow = 0 from
      observedFullArrivalCount_counterexample_add_one ht] at hmem
  norm_num at hmem

/-- **Native optional-stopping obstruction.** The literal real-time arrival
count is not a stopping time for the arrival-indexed observed filtration at
any positive time. -/
theorem not_isStoppingTime_observedFullArrivalCount {t : ℝ} (ht : 0 < t) :
    ¬ IsStoppingTime observedFullFiltration
      (fun z : ObservedFullSegment ↦ (observedFullArrivalCount t z : WithTop ℕ)) := by
  intro hstop
  have hm := hstop 0
  apply not_measurableSet_observedFullArrivalCount_eq_zero ht
  have heq :
      {z : ObservedFullSegment |
        (observedFullArrivalCount t z : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)} =
      {z : ObservedFullSegment | observedFullArrivalCount t z = 0} := by
    ext z
    exact WithTop.coe_le_coe.trans Nat.le_zero
  rw [← heq]
  exact hm

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.StoppingObstruction
