import SquareIce.TorusLimit.WiredPivotalCutArm

/-!
# Disjoint adaptive pivotal families for the wired cut-arm counter

The local two-profile insertion estimate in `WiredPivotalCutArm` is promoted
to finite families without replacing the wired law by independent trials.
Within each level the exact outside-one-site fibres must be pairwise
disjoint.  At level `m + 1`, both profiles of every fibre belong to the
preceding level `m`; only the inserted profile belongs to level `m + 1`.
Consequently the fibre mass is charged to the preceding arm event.

The first global inequality retains the uncovered next-level event as an
explicit probability.  If a family covers every next-level profile, that
term vanishes.  A sequence of such full covers therefore yields
`P(K ≥ m) ≤ (1/2)^m` by induction.  No such geometric cover is constructed
here, and no radius tail, stopped global exploration, `thm:main`, or `qip`
conclusion is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance adaptivePivotalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1000000

/-- The number of points of a finite type satisfying a predicate, as a real. -/
def finiteEventCount {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ∑ ω, if P ω then (1 : ℝ) else 0

/-- One actual profile insertion with precisely the hypotheses of the
accepted local pivotal estimate. -/
structure PivotalFibre (n : ℕ) [NeZero n] (B : Set (Vertex n)) where
  old : NonnegativeTorusHeight n
  new : NonnegativeTorusHeight n
  site : Vertex n
  insertion : ProfileInsertion old new site
  neighboursOne : ∀ u : Vertex n, (torusGraph n).Adj u site →
    torusHeightAt old.1 u = 1
  neighbourExists : ∃ u : Vertex n, (torusGraph n).Adj u site
  oldBoundary : ∀ u ∈ B, 0 < torusHeightAt old.1 u
  siteNotBoundary : site ∉ B
  adjacentFree : Nonempty (AdjacentFreeComponent old B site)

namespace PivotalFibre

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}

/-- Membership in the exact exterior reveal associated with a pivotal fibre. -/
def Mem (f : PivotalFibre n B) (ξ : NonnegativeTorusHeight n) : Prop :=
  OutsideOneSite f.site f.old ξ

/-- An actual insertion fibre contains exactly its old and new profiles. -/
lemma mem_iff (f : PivotalFibre n B) (ξ : NonnegativeTorusHeight n) :
    f.Mem ξ ↔ ξ = f.old ∨ ξ = f.new := by
  exact outsideOneSite_insertion_iff f.insertion f.neighboursOne
    f.neighbourExists ξ

/-- Unnormalized mass of the exact fibre in the actual finite wired sector. -/
def mass (f : PivotalFibre n B) : ℝ :=
  finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
    f.Mem (positiveBoundaryAbsoluteHeight ω))

/-- Unnormalized fibre mass carrying an absolute-profile event. -/
def eventMass (f : PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop) : ℝ :=
  finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
    f.Mem (positiveBoundaryAbsoluteHeight ω) ∧
      A (positiveBoundaryAbsoluteHeight ω))

lemma eventMass_le_mass (f : PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop) :
    f.eventMass A ≤ f.mass := by
  unfold eventMass mass finiteEventCount
  apply Finset.sum_le_sum
  intro ω _hω
  by_cases h : f.Mem (positiveBoundaryAbsoluteHeight ω) ∧
      A (positiveBoundaryAbsoluteHeight ω)
  · simp [h, h.1]
  · simp only [h, if_false]
    split_ifs <;> norm_num

lemma mass_nonneg (f : PivotalFibre n B) : 0 ≤ f.mass := by
  unfold mass finiteEventCount
  positivity

lemma eventMass_nonneg (f : PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop) :
    0 ≤ f.eventMass A := by
  unfold eventMass finiteEventCount
  positivity

/-- **Arbitrary-level local estimate.**  The original signed two-profile
fibre has inserted-event mass at most half its fibre mass. -/
theorem eventMass_le_half_mass [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (f : PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop)
    (hold : ¬ A f.old) (hnew : A f.new) :
    f.eventMass A ≤ (1 : ℝ) / 2 * f.mass := by
  let hBnew := positiveBoundaryCondition_insertion_of_not_mem
    f.insertion B f.oldBoundary f.siteNotBoundary
  letI : Nonempty (AdjacentFreeComponent f.old B f.site) := f.adjacentFree
  have hratio : f.eventMass A / f.mass ≤ (1 : ℝ) / 2 := by
    unfold eventMass mass finiteEventCount Mem
    change (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
      @ite ℝ (OutsideOneSite f.site f.old (positiveBoundaryAbsoluteHeight ω) ∧
          A (positiveBoundaryAbsoluteHeight ω))
        (adaptivePivotalPropDecidable _) 1 0) /
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
        @ite ℝ (OutsideOneSite f.site f.old (positiveBoundaryAbsoluteHeight ω))
          (adaptivePivotalPropDecidable _) 1 0) ≤ _
    calc
      _ = positiveBoundaryWeight (⟨f.new, hBnew⟩ : PositiveBoundaryProfile n B) /
          (positiveBoundaryWeight (⟨f.old, f.oldBoundary⟩ : PositiveBoundaryProfile n B) +
            positiveBoundaryWeight (⟨f.new, hBnew⟩ : PositiveBoundaryProfile n B)) := by
        convert actual_insertion_new_eventRatio B f.insertion f.neighboursOne
          f.neighbourExists f.oldBoundary hBnew A hold hnew using 1
        apply congrArg₂ (· / ·)
        · apply Finset.sum_congr rfl
          intro ω _hω
          by_cases hout : OutsideOneSite f.site f.old (positiveBoundaryAbsoluteHeight ω)
          · by_cases hA : A (positiveBoundaryAbsoluteHeight ω) <;> simp [hout, hA]
          · simp [hout]
        · apply Finset.sum_congr rfl
          intro ω _hω
          by_cases hout : OutsideOneSite f.site f.old (positiveBoundaryAbsoluteHeight ω) <;>
            simp [hout]
      _ ≤ (1 : ℝ) / 2 := by
        rw [actual_insertion_new_weightRatio f.insertion B f.oldBoundary f.siteNotBoundary]
        linarith [one_half_le_insertionOldZeroMass_of_nonempty
          f.insertion B f.oldBoundary f.siteNotBoundary]
  by_cases hm : f.mass = 0
  · have he : f.eventMass A = 0 :=
      le_antisymm (by simpa [hm] using f.eventMass_le_mass A) (f.eventMass_nonneg A)
    simp [he, hm]
  · have hmpos : 0 < f.mass := lt_of_le_of_ne f.mass_nonneg (Ne.symm hm)
    exact (div_le_iff₀ hmpos).1 hratio

end PivotalFibre

/-- Next-level profiles not occurring in any supplied exact fibre. -/
def PivotalUncovered {n : ℕ} [NeZero n] {B : Set (Vertex n)} {ι : Type*}
    (f : ι → PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop)
    (ξ : NonnegativeTorusHeight n) : Prop :=
  A ξ ∧ ¬ ∃ i, (f i).Mem ξ

section FiniteFamily

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- At a point known to lie in one of a pairwise disjoint family, the family
of zero-one indicators sums to exactly one. -/
lemma sum_fibreIndicator_eq_one {F : ι → Ω → Prop}
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ω, F i ω → F j ω → False)
    {ω : Ω} {i : ι} (hi : F i ω) :
    (∑ j, if F j ω then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _hj hji
    have hn : ¬ F j ω := fun hj => hdisjoint (Ne.symm hji) ω hi hj
    simp [hn]
  · simp

/-- Disjoint fibres all contained in an event have additive mass at most the
mass of that event. -/
lemma sum_fibreCount_le_eventCount {F : ι → Ω → Prop} {P : Ω → Prop}
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ω, F i ω → F j ω → False)
    (hsub : ∀ i ω, F i ω → P ω) :
    (∑ i, finiteEventCount (F i)) ≤ finiteEventCount P := by
  unfold finiteEventCount
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _hω
  by_cases h : ∃ i, F i ω
  · obtain ⟨i, hi⟩ := h
    rw [sum_fibreIndicator_eq_one hdisjoint hi]
    simp [hsub i ω hi]
  · push_neg at h
    simp [h]
    split_ifs <;> norm_num

/-- The event count is dominated by the sum of its exact-fibre counts plus
its explicitly uncovered count. -/
lemma eventCount_le_sum_fibreEventCount_add_uncovered
    {F : ι → Ω → Prop} {A : Ω → Prop}
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ω, F i ω → F j ω → False) :
    finiteEventCount A ≤
      (∑ i, finiteEventCount (fun ω => F i ω ∧ A ω)) +
        finiteEventCount (fun ω => A ω ∧ ¬ ∃ i, F i ω) := by
  unfold finiteEventCount
  rw [Finset.sum_comm]
  have hs : (∑ ω, if A ω then (1 : ℝ) else 0) ≤
      ∑ ω, ((∑ i, if F i ω ∧ A ω then (1 : ℝ) else 0) +
        if A ω ∧ ¬ ∃ i, F i ω then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro ω _hω
    by_cases hA : A ω
    · by_cases h : ∃ i, F i ω
      · obtain ⟨i, hi⟩ := h
        have hone : (∑ j, if F j ω ∧ A ω then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [hi, hA]
          · intro j _hj hji
            have hn : ¬ (F j ω ∧ A ω) := fun hj =>
              hdisjoint (Ne.symm hji) ω hi hj.1
            simp [hn]
          · simp
        rw [hone]
        have hex : ∃ i, F i ω := ⟨i, hi⟩
        simp [hA, hex]
      · simp [hA, h]
    · simp [hA]
  convert hs using 1
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro ω _hω
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases h : F i ω ∧ A ω <;> simp [h]
  · apply Finset.sum_congr rfl
    intro ω _hω
    by_cases h : A ω ∧ ¬ ∃ i, F i ω <;> simp [h]

end FiniteFamily

/-- Convert an arbitrary finite wired-sector average into its exact
unnormalized event count. -/
lemma integral_wired_indicator_eq_count_div_card
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (P : PositiveBoundaryZeroWindingEnvironment n B → Prop) :
    (∫ ω, (if P ω then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B) =
      finiteEventCount P /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
  unfold positiveBoundaryZeroWindingMeasure finiteEventCount
  exact integral_uniformPmfMeasure _

/-- **Disjoint-family estimate with an explicit coverage remainder.**  Both
branches of every fibre belong to the preceding event `P`; only its inserted
branch belongs to the next event `A`.  No independence or global coverage is
assumed. -/
theorem finiteEventCount_pivotalFamily_le_half_previous_add_uncovered
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ι : Type*} [Fintype ι] (f : ι → PivotalFibre n B)
    (P A : NonnegativeTorusHeight n → Prop)
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ξ,
      (f i).Mem ξ → (f j).Mem ξ → False)
    (hprev : ∀ i, P (f i).old ∧ P (f i).new)
    (hold : ∀ i, ¬ A (f i).old) (hnew : ∀ i, A (f i).new) :
    finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        A (positiveBoundaryAbsoluteHeight ω)) ≤
      (1 : ℝ) / 2 * finiteEventCount
        (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          P (positiveBoundaryAbsoluteHeight ω)) +
      finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        PivotalUncovered f A (positiveBoundaryAbsoluteHeight ω)) := by
  unfold PivotalUncovered
  let F : ι → PositiveBoundaryZeroWindingEnvironment n B → Prop := fun i ω => (f i).Mem (positiveBoundaryAbsoluteHeight ω)
  have hd : ∀ {i j : ι}, i ≠ j → ∀ (ω : PositiveBoundaryZeroWindingEnvironment n B), (f i).Mem (positiveBoundaryAbsoluteHeight ω) → (f j).Mem (positiveBoundaryAbsoluteHeight ω) → False := by
    intro i j hij ω hi hj
    exact hdisjoint hij _ hi hj
  have hprevF : ∀ i (ω : PositiveBoundaryZeroWindingEnvironment n B), (f i).Mem (positiveBoundaryAbsoluteHeight ω) → P (positiveBoundaryAbsoluteHeight ω) := by
    intro i ω hi
    rcases ((f i).mem_iff _).1 hi with h | h
    · change P (positiveBoundaryAbsoluteHeight ω)
      rw [h]
      exact (hprev i).1
    · change P (positiveBoundaryAbsoluteHeight ω)
      rw [h]
      exact (hprev i).2
  have hlocal : ∀ i, finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B => (f i).Mem (positiveBoundaryAbsoluteHeight ω) ∧
      A (positiveBoundaryAbsoluteHeight ω)) ≤
      (1 : ℝ) / 2 * finiteEventCount (F i) := by
    intro i
    exact (f i).eventMass_le_half_mass A (hold i) (hnew i)
  have hsum : (∑ i, finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B => (f i).Mem (positiveBoundaryAbsoluteHeight ω) ∧
      A (positiveBoundaryAbsoluteHeight ω))) ≤
      (1 : ℝ) / 2 * finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        P (positiveBoundaryAbsoluteHeight ω)) := by
    calc
      _ ≤ ∑ i, ((1 : ℝ) / 2 * finiteEventCount (F i)) :=
        Finset.sum_le_sum (fun i _hi => hlocal i)
      _ = (1 : ℝ) / 2 * ∑ i, finiteEventCount (F i) := by
        rw [Finset.mul_sum]
      _ ≤ (1 : ℝ) / 2 * finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          P (positiveBoundaryAbsoluteHeight ω)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact sum_fibreCount_le_eventCount
          (Ω := PositiveBoundaryZeroWindingEnvironment n B) (F := F)
          (P := fun ω => P (positiveBoundaryAbsoluteHeight ω)) hd hprevF
  have hcover : finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B => A (positiveBoundaryAbsoluteHeight ω)) ≤
      (∑ i, finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B => (f i).Mem (positiveBoundaryAbsoluteHeight ω) ∧
        A (positiveBoundaryAbsoluteHeight ω))) +
      finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        A (positiveBoundaryAbsoluteHeight ω) ∧ ¬ ∃ i, (f i).Mem
          (positiveBoundaryAbsoluteHeight ω)) := by
    exact eventCount_le_sum_fibreEventCount_add_uncovered
      (Ω := PositiveBoundaryZeroWindingEnvironment n B) (F := F)
      (A := fun ω => A (positiveBoundaryAbsoluteHeight ω)) hd
  nlinarith [hcover, hsum]

/-- Normalized finite-wired form of the disjoint-family estimate. -/
theorem integral_pivotalFamily_le_half_previous_add_uncovered
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ι : Type*} [Fintype ι] (f : ι → PivotalFibre n B)
    (P A : NonnegativeTorusHeight n → Prop)
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ξ,
      (f i).Mem ξ → (f j).Mem ξ → False)
    (hprev : ∀ i, P (f i).old ∧ P (f i).new)
    (hold : ∀ i, ¬ A (f i).old) (hnew : ∀ i, A (f i).new) :
    (∫ ω, (if A (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (1 : ℝ) / 2 *
        (∫ ω, (if P (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
          ∂positiveBoundaryZeroWindingMeasure n B) +
      (∫ ω, (if PivotalUncovered f A (positiveBoundaryAbsoluteHeight ω)
          then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) := by
  have htotal := finiteEventCount_pivotalFamily_le_half_previous_add_uncovered
    B f P A hdisjoint hprev hold hnew
  rw [integral_wired_indicator_eq_count_div_card,
    integral_wired_indicator_eq_count_div_card,
    integral_wired_indicator_eq_count_div_card]
  calc
    _ ≤ ((1 : ℝ) / 2 * finiteEventCount
          (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
            P (positiveBoundaryAbsoluteHeight ω)) +
        finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          PivotalUncovered f A (positiveBoundaryAbsoluteHeight ω))) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by
      exact div_le_div_of_nonneg_right htotal (by positivity)
    _ = _ := by ring

/-- One-step remainder estimate for the literal scaled cut-arm counter. -/
theorem integral_cutArm_succ_le_half_previous_add_uncovered
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    {ι : Type*} [Fintype ι] (seed : Lattice) (R r : ℝ) (m : ℕ)
    (f : ι → PivotalFibre n B)
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ξ,
      (f i).Mem ξ → (f j).Mem ξ → False)
    (hprevOld : ∀ i, AbsoluteCutArmTail seed R r m (f i).old)
    (hprevNew : ∀ i, AbsoluteCutArmTail seed R r m (f i).new)
    (hold : ∀ i, ¬ AbsoluteCutArmTail seed R r (m + 1) (f i).old)
    (hnew : ∀ i, AbsoluteCutArmTail seed R r (m + 1) (f i).new) :
    (∫ ω, (if AbsoluteCutArmTail seed R r (m + 1)
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (1 : ℝ) / 2 *
        (∫ ω, (if AbsoluteCutArmTail seed R r m
            (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
          ∂positiveBoundaryZeroWindingMeasure n B) +
      (∫ ω, (if PivotalUncovered f (AbsoluteCutArmTail seed R r (m + 1))
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) := by
  exact integral_pivotalFamily_le_half_previous_add_uncovered B f
    (AbsoluteCutArmTail seed R r m) (AbsoluteCutArmTail seed R r (m + 1))
    hdisjoint (fun i => ⟨hprevOld i, hprevNew i⟩) hold hnew

/-- A level-by-level family of actual disjoint pivotal covers.  At stage `m`,
the old profile has at least `m` but fewer than `m + 1` defects, while the
inserted profile has at least `m + 1`.  Full coverage of every next-level
profile is deliberately a field: it is the unresolved geometric input. -/
structure AdaptiveCutArmCover (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (seed : Lattice) (R r : ℝ) where
  Index : ℕ → Type
  fintype : ∀ m, Fintype (Index m)
  fibre : ∀ m, Index m → PivotalFibre n B
  disjoint : ∀ m {i j : Index m}, i ≠ j → ∀ ξ,
    (fibre m i).Mem ξ → (fibre m j).Mem ξ → False
  previousOld : ∀ m i, AbsoluteCutArmTail seed R r m (fibre m i).old
  oldNotNext : ∀ m i, ¬ AbsoluteCutArmTail seed R r (m + 1) (fibre m i).old
  nextNew : ∀ m i, AbsoluteCutArmTail seed R r (m + 1) (fibre m i).new
  covers : ∀ m ξ, AbsoluteCutArmTail seed R r (m + 1) ξ →
    ∃ i, (fibre m i).Mem ξ

namespace AdaptiveCutArmCover

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)} {seed : Lattice} {R r : ℝ}

/-- The inserted branch of a level cover belongs to the preceding history as
well as to the next level, by the literal counter monotonicity. -/
lemma previousNew (C : AdaptiveCutArmCover n B seed R r) (m : ℕ) (i : C.Index m) :
    AbsoluteCutArmTail seed R r m (C.fibre m i).new := by
  have h := C.nextNew m i
  exact le_trans (Nat.le_succ m) h

/-- A full adaptive level cover removes the explicit uncovered probability. -/
theorem integral_next_le_half_previous [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (C : AdaptiveCutArmCover n B seed R r) (m : ℕ) :
    (∫ ω, (if AbsoluteCutArmTail seed R r (m + 1)
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
        ∂positiveBoundaryZeroWindingMeasure n B) ≤
      (1 : ℝ) / 2 *
        (∫ ω, (if AbsoluteCutArmTail seed R r m
            (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
          ∂positiveBoundaryZeroWindingMeasure n B) := by
  letI : ∀ k, Fintype (C.Index k) := C.fintype
  have h := integral_cutArm_succ_le_half_previous_add_uncovered B seed R r m
    (C.fibre m) (C.disjoint m) (C.previousOld m) (C.previousNew m)
    (C.oldNotNext m) (C.nextNew m)
  have hz : (∫ ω, (if PivotalUncovered (C.fibre m)
        (AbsoluteCutArmTail seed R r (m + 1)) (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) = 0 := by
    have hfun : (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        if PivotalUncovered (C.fibre m) (AbsoluteCutArmTail seed R r (m + 1))
          (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0) = fun _ => 0 := by
      funext ω
      by_cases hu : PivotalUncovered (C.fibre m) (AbsoluteCutArmTail seed R r (m + 1))
        (positiveBoundaryAbsoluteHeight ω)
      · exact False.elim (hu.2 (C.covers m _ hu.1))
      · simp [hu]
    rw [hfun]
    simp
  rw [hz, add_zero] at h
  exact h

/-- **Geometric arm-level decay from actual full pivotal covers.**  This is a
conditional input theorem: it does not construct `C`, prove global stopped
coverage, or estimate a component-radius tail. -/
theorem integral_cutArmTail_le_pow_half [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (C : AdaptiveCutArmCover n B seed R r) (m : ℕ) :
    (∫ ω, (if AbsoluteCutArmTail seed R r m
        (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤ ((1 : ℝ) / 2) ^ m := by
  induction m with
  | zero =>
      have hfun : (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          if AbsoluteCutArmTail seed R r 0 (positiveBoundaryAbsoluteHeight ω)
            then (1 : ℝ) else 0) = fun _ => 1 := by
        funext ω
        simp [AbsoluteCutArmTail]
      rw [hfun]
      simp
  | succ m ih =>
      calc
        _ ≤ (1 : ℝ) / 2 *
            (∫ ω, (if AbsoluteCutArmTail seed R r m
                (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
              ∂positiveBoundaryZeroWindingMeasure n B) :=
          C.integral_next_le_half_previous m
        _ ≤ (1 : ℝ) / 2 * ((1 : ℝ) / 2) ^ m :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ((1 : ℝ) / 2) ^ (m + 1) := by ring

end AdaptiveCutArmCover

end
end SquareIce.TorusLimit
