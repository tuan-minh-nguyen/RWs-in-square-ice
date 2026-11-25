import SquareIce.Probability.ScaledSquareIceEvaluationMeasurability

/-!
# First spatial exit of the raw full-plane walk

The exit index below is the least skeleton index at which the Euclidean norm of
`displacement` from the deterministic start reaches a radius.  `none` records
that no such index exists.  At a positive radius the initial displacement is
strictly inside the ball, and the one-step estimate gives strict containment
in the ball enlarged by one.  This is a deterministic path construction, not
a finite-grid hitting time and not an assertion that the exit is almost surely
finite.

The realized-clock event records exits whose skeleton index is at most the
actual count at a fixed nonnegative time.  It is measurable on the entire
clock/skeleton product, including the regular fallback clock.  No Brownian
escape theorem, weak convergence, corrector bound or tightness is asserted.
-/

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk

open InfiniteVolume

noncomputable section

private noncomputable def firstExit {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (X : ℕ → E) : WithTop ℕ :=
  by
    classical
    exact if h : ∃ k, a ≤ ‖X k‖ then (Nat.find h : WithTop ℕ) else ⊤

private lemma firstExit_eq_coe_iff {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (X : ℕ → E) (k : ℕ) :
    firstExit a X = (k : WithTop ℕ) ↔
      a ≤ ‖X k‖ ∧ ∀ j < k, ‖X j‖ < a := by
  classical
  by_cases h : ∃ k, a ≤ ‖X k‖
  · simp only [firstExit, dif_pos h]
    norm_cast
    rw [Nat.find_eq_iff h]
    simp only [not_le]
  · have hall : ∀ k, ‖X k‖ < a := fun k =>
      lt_of_not_ge (fun hk => h ⟨k, hk⟩)
    simp [firstExit, h, not_le, hall]

private lemma firstExit_eq_top_iff {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (X : ℕ → E) :
    firstExit a X = ⊤ ↔ ∀ k, ‖X k‖ < a := by
  classical
  by_cases h : ∃ k, a ≤ ‖X k‖
  · have hn : ¬ ∀ k, ‖X k‖ < a := by
      intro hall
      obtain ⟨k, hk⟩ := h
      exact (not_lt_of_ge hk) (hall k)
    simp [firstExit, h, hn]
  · have hall : ∀ k, ‖X k‖ < a := fun k =>
      lt_of_not_ge (fun hk => h ⟨k, hk⟩)
    simp [firstExit, h, hall]

/-- The first skeleton exit from the open ball of radius `a`, or `⊤` when
there is no exit.  The norm is applied after the native Euclidean embedding. -/
noncomputable def rawFirstExit (a : ℝ) (start : Lattice)
    (C : ℕ → Choice) : WithTop ℕ :=
  firstExit a (fun k => SquareIce.euclideanEmbed (displacement start C k))

/-- A finite value `k` is exactly the outside-at-`k` and strictly-inside-before-`k`
convention.  No finiteness hypothesis is hidden in this characterization. -/
theorem rawFirstExit_eq_coe_iff (a : ℝ) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    rawFirstExit a start C = (k : WithTop ℕ) ↔
      a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖ ∧
        ∀ j < k, ‖SquareIce.euclideanEmbed (displacement start C j)‖ < a :=
  firstExit_eq_coe_iff _ _ _

/-- `⊤` says precisely that every skeleton displacement is strictly inside
the open ball. -/
theorem rawFirstExit_eq_top_iff (a : ℝ) (start : Lattice)
    (C : ℕ → Choice) :
    rawFirstExit a start C = ⊤ ↔
      ∀ k, ‖SquareIce.euclideanEmbed (displacement start C k)‖ < a :=
  firstExit_eq_top_iff _ _

/-- At a positive radius, the actual first-exit displacement is outside the
original closed threshold and strictly inside the radius enlarged by one. -/
theorem norm_rawDisplacement_firstExit_lt_add_one
    {a : ℝ} (ha : 0 < a) {start : Lattice} {C : ℕ → Choice} {k : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) :
    a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖ ∧
      ‖SquareIce.euclideanEmbed (displacement start C k)‖ < a + 1 := by
  have hspec := (rawFirstExit_eq_coe_iff a start C k).1 hk
  refine ⟨hspec.1, ?_⟩
  have hk0 : k ≠ 0 := by
    intro hk0
    subst k
    have hzero : ‖SquareIce.euclideanEmbed (displacement start C 0)‖ = 0 := by
      simp [displacement_zero, SquareIce.euclideanEmbed_zero]
    rw [hzero] at hspec
    linarith [hspec.1]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hstep := unitStep_increment_norm (isUnitStepPath_displacement start C) j
  calc
    ‖SquareIce.euclideanEmbed (displacement start C (j + 1))‖ =
        ‖SquareIce.euclideanEmbed (displacement start C j) +
          (SquareIce.euclideanEmbed (displacement start C (j + 1)) -
            SquareIce.euclideanEmbed (displacement start C j))‖ := by congr 1; abel
    _ ≤ ‖SquareIce.euclideanEmbed (displacement start C j)‖ +
        ‖SquareIce.euclideanEmbed (displacement start C (j + 1)) -
          SquareIce.euclideanEmbed (displacement start C j)‖ := norm_add_le _ _
    _ = ‖SquareIce.euclideanEmbed (displacement start C j)‖ + 1 := by rw [hstep]
    _ < a + 1 := by linarith [hspec.2 j (Nat.lt_succ_self j)]

/-- The embedded actual walk position at first exit is in the open ball about
its embedded start with radius `a + 1`. -/
theorem rawFirstExit_walkState_mem_enlargedBall
    {a : ℝ} (ha : 0 < a) {start : Lattice} {C : ℕ → Choice} {k : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) :
    SquareIce.euclideanEmbed (walkState start C k) ∈
      Metric.ball (SquareIce.euclideanEmbed start) (a + 1) := by
  have hnorm := (norm_rawDisplacement_firstExit_lt_add_one ha hk).2
  rw [Metric.mem_ball, dist_eq_norm, walkState_eq_start_add_displacement,
    SquareIce.euclideanEmbed_add]
  simpa using hnorm

/-- Every strictly earlier actual walk position is inside the original open
ball about the start. -/
theorem dist_walkState_start_lt_of_lt_rawFirstExit
    {a : ℝ} {start : Lattice} {C : ℕ → Choice} {k j : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) (hj : j < k) :
    dist (SquareIce.euclideanEmbed (walkState start C j))
      (SquareIce.euclideanEmbed start) < a := by
  have hnorm := ((rawFirstExit_eq_coe_iff a start C k).1 hk).2 j hj
  rw [dist_eq_norm, walkState_eq_start_add_displacement,
    SquareIce.euclideanEmbed_add]
  simpa using hnorm

/-- At first exit, the actual walk position has reached the original threshold. -/
theorem le_dist_walkState_start_rawFirstExit
    {a : ℝ} {start : Lattice} {C : ℕ → Choice} {k : ℕ}
    (hk : rawFirstExit a start C = (k : WithTop ℕ)) :
    a ≤ dist (SquareIce.euclideanEmbed (walkState start C k))
      (SquareIce.euclideanEmbed start) := by
  have hnorm := ((rawFirstExit_eq_coe_iff a start C k).1 hk).1
  rw [dist_eq_norm, walkState_eq_start_add_displacement,
    SquareIce.euclideanEmbed_add]
  simpa using hnorm

private lemma measurable_rawDisplacementNorm (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice =>
      ‖SquareIce.euclideanEmbed (displacement start C k)‖) := by
  have hd : Measurable (fun C : ℕ → Choice => displacement start C k) :=
    (measurable_of_countable (fun x : Lattice => x - start)).comp
      (measurable_walkState start k)
  exact measurable_norm.comp ((measurable_of_countable SquareIce.euclideanEmbed).comp hd)

private lemma measurableSet_rawFirstExit_eq_coe (a : ℝ) (start : Lattice)
    (k : ℕ) :
    MeasurableSet {C : ℕ → Choice | rawFirstExit a start C = (k : WithTop ℕ)} := by
  have hset : {C : ℕ → Choice | rawFirstExit a start C = (k : WithTop ℕ)} =
      {C : ℕ → Choice |
        a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖} ∩
        ⋂ j, ⋂ (_ : j < k),
          {C : ℕ → Choice |
            ‖SquareIce.euclideanEmbed (displacement start C j)‖ < a} := by
    ext C
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact rawFirstExit_eq_coe_iff a start C k
  rw [hset]
  exact (measurableSet_le measurable_const (measurable_rawDisplacementNorm start k)).inter
    (.iInter fun j => .iInter fun _ =>
      measurableSet_lt (measurable_rawDisplacementNorm start j) measurable_const)

private lemma measurableSet_rawFirstExit_eq_top (a : ℝ) (start : Lattice) :
    MeasurableSet {C : ℕ → Choice | rawFirstExit a start C = ⊤} := by
  have hset : {C : ℕ → Choice | rawFirstExit a start C = ⊤} =
      ⋂ k, {C : ℕ → Choice |
        ‖SquareIce.euclideanEmbed (displacement start C k)‖ < a} := by
    ext C
    simp only [mem_ofPred_eq, mem_iInter]
    exact rawFirstExit_eq_top_iff a start C
  rw [hset]
  exact .iInter fun k => measurableSet_lt
    (measurable_rawDisplacementNorm start k) measurable_const

/-- The `WithTop`-valued raw first-exit index is measurable for the product Borel
structure on choice sequences. -/
theorem measurable_rawFirstExit (a : ℝ) (start : Lattice) :
    Measurable (rawFirstExit a start) := by
  apply measurable_to_countable
  intro C
  cases h : rawFirstExit a start C with
  | top =>
      convert measurableSet_rawFirstExit_eq_top a start using 1
      ext D
      simp
  | coe k =>
      convert measurableSet_rawFirstExit_eq_coe a start k using 1
      ext D
      simp

/-- The raw exits occurring through skeleton index `n`. -/
def rawExitWithin (a : ℝ) (start : Lattice) (n : ℕ) : Set (ℕ → Choice) :=
  {C | ∃ k ≤ n, a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖}

/-- Bounded-horizon occurrence is equivalent to the optional first exit being
present and no larger than the horizon. -/
theorem mem_rawExitWithin_iff (a : ℝ) (start : Lattice) (n : ℕ)
    (C : ℕ → Choice) :
    C ∈ rawExitWithin a start n ↔
      ∃ k : ℕ, rawFirstExit a start C = (k : WithTop ℕ) ∧ k ≤ n := by
  constructor
  · rintro ⟨k, hk, hout⟩
    have hex : ∃ j, a ≤ ‖SquareIce.euclideanEmbed (displacement start C j)‖ :=
      ⟨k, hout⟩
    have hfirst : rawFirstExit a start C = (Nat.find hex : WithTop ℕ) := by
      simp [rawFirstExit, firstExit, hex]
    exact ⟨Nat.find hex, hfirst, (Nat.find_le hout).trans hk⟩
  · rintro ⟨k, hk, hkn⟩
    exact ⟨k, hkn, ((rawFirstExit_eq_coe_iff a start C k).1 hk).1⟩

/-- Every bounded raw-exit event is measurable. -/
theorem measurableSet_rawExitWithin (a : ℝ) (start : Lattice) (n : ℕ) :
    MeasurableSet (rawExitWithin a start n) := by
  have hset : rawExitWithin a start n =
      ⋃ k, ⋃ (_ : k ≤ n), {C : ℕ → Choice |
        a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖} := by
    ext C
    simp [rawExitWithin]
  rw [hset]
  exact .iUnion fun k => .iUnion fun _ =>
    measurableSet_le measurable_const (measurable_rawDisplacementNorm start k)

/-- Enlarging a finite skeleton horizon preserves its exit event. -/
theorem rawExitWithin_mono (a : ℝ) (start : Lattice) {m n : ℕ} (hmn : m ≤ n) :
    rawExitWithin a start m ⊆ rawExitWithin a start n := by
  intro C hC
  rw [mem_rawExitWithin_iff] at hC ⊢
  obtain ⟨k, hk, hkm⟩ := hC
  exact ⟨k, hk, hkm.trans hmn⟩

/-- On the actual clock/skeleton sample space, the raw exits whose index has
been realized by nonnegative time `t`. -/
def realizedRawExitEvent (a : ℝ) (start : Lattice) (t : ℝ≥0) :
    Set (RateTwoClockSpace × (ℕ → Choice)) :=
  {z | ∃ k : ℕ, rawFirstExit a start z.2 = (k : WithTop ℕ) ∧
    k ≤ ClockBridge.realizedCount z.1 t}

/-- The realized-count bounded exit event is exactly the raw bounded-exit
condition on the skeleton coordinate. -/
theorem mem_realizedRawExitEvent_iff (a : ℝ) (start : Lattice) (t : ℝ≥0)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    z ∈ realizedRawExitEvent a start t ↔
      ∃ k : ℕ, k ≤ ClockBridge.realizedCount z.1 t ∧
        a ≤ ‖SquareIce.euclideanEmbed (displacement start z.2 k)‖ := by
  change (∃ k : ℕ, rawFirstExit a start z.2 = (k : WithTop ℕ) ∧
    k ≤ ClockBridge.realizedCount z.1 t) ↔ _
  exact (mem_rawExitWithin_iff a start (ClockBridge.realizedCount z.1 t) z.2).symm

/-- Realized-count bounded raw-exit events are measurable on the whole sample
space, including every fallback clock. -/
theorem measurableSet_realizedRawExitEvent (a : ℝ) (start : Lattice) (t : ℝ≥0) :
    MeasurableSet (realizedRawExitEvent a start t) := by
  have hset : realizedRawExitEvent a start t =
      ⋃ k : ℕ, {z : RateTwoClockSpace × (ℕ → Choice) |
          rawFirstExit a start z.2 = (k : WithTop ℕ)} ∩
        {z : RateTwoClockSpace × (ℕ → Choice) |
          k ≤ ClockBridge.realizedCount z.1 t} := by
    ext z
    simp [realizedRawExitEvent]
  rw [hset]
  refine .iUnion fun k => ((measurableSet_rawFirstExit_eq_coe a start k).preimage
    measurable_snd).inter ?_
  exact measurableSet_le measurable_const
    ((ContinuousNaturalFiltration.measurable_realizedCount t).comp measurable_fst)

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

open InfiniteVolume

noncomputable section

/-- Enlarging realized time preserves the corresponding exit event, by the
actual realized clock's count monotonicity. -/
theorem realizedRawExitEvent_mono (a : ℝ) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    realizedRawExitEvent a start s ⊆ realizedRawExitEvent a start t := by
  intro z hz
  rw [mem_realizedRawExitEvent_iff] at hz ⊢
  obtain ⟨k, hks, hout⟩ := hz
  exact ⟨k, hks.trans (ClockBridge.monotone_realizedCount z.1 hst), hout⟩

/-- A realized-time exit supplies a first exit index bounded by the realized
count, with the actual walk position in the enlarged ball. -/
theorem exists_realizedFirstExit_walkState_mem_enlargedBall
    {a : ℝ} (ha : 0 < a) {start : Lattice} {t : ℝ≥0}
    {z : RateTwoClockSpace × (ℕ → Choice)}
    (hz : z ∈ realizedRawExitEvent a start t) :
    ∃ k : ℕ, rawFirstExit a start z.2 = (k : WithTop ℕ) ∧
      k ≤ ClockBridge.realizedCount z.1 t ∧
      SquareIce.euclideanEmbed (walkState start z.2 k) ∈
        Metric.ball (SquareIce.euclideanEmbed start) (a + 1) := by
  obtain ⟨k, hk, hkt⟩ := hz
  exact ⟨k, hk, hkt, rawFirstExit_walkState_mem_enlargedBall ha hk⟩

end
end SquareIce.FullPlaneWalk
