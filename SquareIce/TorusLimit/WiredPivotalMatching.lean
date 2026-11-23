import SquareIce.TorusLimit.WiredAdaptivePivotalBudget

/-!
# Quantitative disjoint packings of actual pivotal fibres

The strict full-cover problem for `PivotalFibre` is obstructed already at the
first level by the flat odd profile.  This module addresses a different,
well-posed finite question.  Every old/next pivotal transition can be
enumerated, because a `PivotalFibre` is determined by its old profile, new
profile and site.  Old/next status rules out every old--new collision.  Thus
an old/new-key matching is automatically a family of disjoint exact
outside-one-site fibres.

A maximum-weight greedy argument produces such a matching.  The weight is an
arbitrary nonnegative finite weight in the abstract theorem, and is the actual
unnormalized wired mass above the inserted profile in the application.  If
`d` bounds the cardinality of every closed conflict neighbourhood, the
retained weight is at least `1/d` of the original weight.  Taking `d` to be
`fibreConflictDegree` makes this statement completely unconditional for any
finite candidate set; no bounded-degree hypothesis is hidden in the theorem.

The combinatorial mechanism is independently implemented after inspecting
`ElboimSly.Paper.Heavy.Six.greedy_separated` at
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46` (Apache-2.0, Lean 4.35.0).
That source uses induction after deleting a bounded closed neighbourhood.  We
keep a maximum-weight deletion charge here instead.  The finite old/right-key
matching mechanism was also checked against
`Cslib.Algorithms.Lean.BipartiteMatching.IsMatching` in Atlas at
`640a566a380c30f7eaa05a9349e635d32ca710bf` (Apache-2.0, Lean 4.35.0).
Neither public source is imported or elaborated here.
-/

open scoped BigOperators ENNReal Classical
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- Two finite candidates conflict when their old keys or their new keys
agree.  For pivotal old/next transitions these are exactly the possible
collisions of their two-profile classes. -/
def FibreKeyConflict {ι ζ : Type*} (old new : ι → ζ) (i j : ι) : Prop :=
  old i = old j ∨ new i = new j

/-- A finite old/new-key matching. -/
def FibreKeyIndependent {ι ζ : Type*} (old new : ι → ζ)
    (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ FibreKeyConflict old new i j

/-- The worst closed old/new-conflict neighbourhood size in a finite set.
This is a computed finite quantity, not a standing geometric hypothesis. -/
noncomputable def fibreConflictDegree {ι ζ : Type*} (old new : ι → ζ)
    (S : Finset ι) : ℕ :=
  S.sup fun i => (S.filter fun j => FibreKeyConflict old new i j).card

lemma fibreConflict_refl {ι ζ : Type*} (old new : ι → ζ) (i : ι) :
    FibreKeyConflict old new i i :=
  Or.inl rfl

lemma fibreConflict_symm {ι ζ : Type*} {old new : ι → ζ} {i j : ι}
    (h : FibreKeyConflict old new i j) : FibreKeyConflict old new j i := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

section WeightedGreedy

variable {ι ζ : Type*} (old new : ι → ζ) (w : ι → ℝ)

/-- **Maximum-weight greedy packing with exact neighbourhood loss.** -/
theorem exists_weighted_fibreKey_packing (hw : ∀ i, 0 ≤ w i) (d : ℕ)
    (S : Finset ι)
    (hdeg : ∀ i ∈ S, (S.filter fun j => FibreKeyConflict old new i j).card ≤ d) :
    ∃ A : Finset ι, A ⊆ S ∧ FibreKeyIndependent old new A ∧
      (S = ∅ ∨ A.Nonempty) ∧ (∑ i ∈ S, w i) ≤ (d : ℝ) * ∑ i ∈ A, w i := by
  induction' hS : S.card using Nat.strong_induction_on with m ih generalizing S
  by_cases hemp : S = ∅
  · refine ⟨∅, by simp, by simp [FibreKeyIndependent], Or.inl hemp, ?_⟩
    simp [hemp]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S w ⟨x, hx⟩
  let N : Finset ι := S.filter fun j => FibreKeyConflict old new x j
  let T : Finset ι := S \ N
  have hxN : x ∈ N := by simp [N, hx, fibreConflict_refl old new x]
  have hNS : N ⊆ S := Finset.filter_subset _ _
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hlt : T.card < m := by
    rw [← hS]
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hTS |>.2
      ⟨x, hx, fun h => (Finset.mem_sdiff.1 h).2 hxN⟩)
  have hdegT : ∀ i ∈ T,
      (T.filter fun j => FibreKeyConflict old new i j).card ≤ d := by
    intro i hi
    apply le_trans (Finset.card_le_card ?_) (hdeg i (hTS hi))
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hTS hj.1, hj.2⟩
  obtain ⟨A, hAT, hAind, _hAne, hmass⟩ := ih T.card hlt T hdegT rfl
  have hxA : x ∉ A := by
    intro hxA
    have hxT := hAT hxA
    exact (Finset.mem_sdiff.1 hxT).2 hxN
  refine ⟨insert x A, ?_, ?_, Or.inr ⟨x, Finset.mem_insert_self x A⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · exact hTS (hAT hy)
  · intro i hi j hj hij hconf
    have hnot (a : ι) (ha : a ∈ A) : ¬ FibreKeyConflict old new x a := by
      intro hxa
      have haT := hAT ha
      have haS := hTS haT
      have haN : a ∈ N := by
        simp only [N, Finset.mem_filter]
        exact ⟨haS, hxa⟩
      exact (Finset.mem_sdiff.1 haT).2 haN
    rcases Finset.mem_insert.1 hi with hix | hi
    · rcases Finset.mem_insert.1 hj with hjx | hj
      · exact hij (hix.trans hjx.symm)
      · apply hnot j hj
        rwa [← hix]
    · rcases Finset.mem_insert.1 hj with hjx | hj
      · apply hnot i hi
        have hc : FibreKeyConflict old new j i :=
          fibreConflict_symm (old := old) (new := new) hconf
        simpa [hjx] using hc
      · exact hAind i hi j hj hij hconf
  · have hNweight : (∑ y ∈ N, w y) ≤ (d : ℝ) * w x := by
      calc
        (∑ y ∈ N, w y) ≤ ∑ _y ∈ N, w x := by
          apply Finset.sum_le_sum
          intro y hy
          exact hmax y (hNS hy)
        _ = (N.card : ℝ) * w x := by simp [nsmul_eq_mul]
        _ ≤ (d : ℝ) * w x := by
          apply mul_le_mul_of_nonneg_right _ (hw x)
          exact_mod_cast hdeg x hx
    have hsplit : (∑ y ∈ T, w y) + (∑ y ∈ N, w y) = ∑ y ∈ S, w y := by
      exact Finset.sum_sdiff hNS
    have hInsert : (∑ y ∈ insert x A, w y) = w x + ∑ y ∈ A, w y :=
      Finset.sum_insert hxA
    calc
      (∑ y ∈ S, w y) = (∑ y ∈ T, w y) + ∑ y ∈ N, w y := hsplit.symm
      _ ≤ (d : ℝ) * (∑ y ∈ A, w y) + (d : ℝ) * w x :=
        add_le_add hmass hNweight
      _ = (d : ℝ) * (w x + ∑ y ∈ A, w y) := by ring
      _ = (d : ℝ) * ∑ y ∈ insert x A, w y := by rw [hInsert]

/-- The greedy packing exists with the exact finite conflict degree of the
input set.  In particular no numerical degree assumption is required. -/
theorem exists_fibreKey_packing_degree (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    ∃ A : Finset ι, A ⊆ S ∧ FibreKeyIndependent old new A ∧
      (S = ∅ ∨ A.Nonempty) ∧
      (∑ i ∈ S, w i) ≤ (fibreConflictDegree old new S : ℝ) * ∑ i ∈ A, w i := by
  apply exists_weighted_fibreKey_packing old new w hw _ S
  intro i hi
  exact Finset.le_sup (f := fun i =>
    (S.filter fun j => FibreKeyConflict old new i j).card) hi

/-- A chosen packing with the exact finite conflict degree. -/
noncomputable def weightedFibreKeyPacking (hw : ∀ i, 0 ≤ w i) (S : Finset ι) : Finset ι :=
  Classical.choose (exists_fibreKey_packing_degree old new w hw S)

lemma weightedFibreKeyPacking_spec (hw : ∀ i, 0 ≤ w i) (S : Finset ι) :
    weightedFibreKeyPacking old new w hw S ⊆ S ∧
      FibreKeyIndependent old new (weightedFibreKeyPacking old new w hw S) ∧
      (S = ∅ ∨ (weightedFibreKeyPacking old new w hw S).Nonempty) ∧
      (∑ i ∈ S, w i) ≤ (fibreConflictDegree old new S : ℝ) *
        ∑ i ∈ weightedFibreKeyPacking old new w hw S, w i :=
  Classical.choose_spec (exists_fibreKey_packing_degree old new w hw S)

end WeightedGreedy

/-- A `PivotalFibre` has no data beyond its two profiles and site. -/
def pivotalFibreKey {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (f : PivotalFibre n B) :
    NonnegativeTorusHeight n × NonnegativeTorusHeight n × Vertex n :=
  (f.old, f.new, f.site)

lemma pivotalFibreKey_injective {n : ℕ} [NeZero n] {B : Set (Vertex n)} :
    Function.Injective (@pivotalFibreKey n _ B) := by
  rintro ⟨old, new, site, insertion, neighboursOne, neighbourExists, oldBoundary,
    siteNotBoundary, adjacentFree⟩
  rintro ⟨old', new', site', insertion', neighboursOne', neighbourExists', oldBoundary',
    siteNotBoundary', adjacentFree'⟩ h
  simp only [pivotalFibreKey, Prod.mk.injEq] at h
  obtain ⟨ho, hn, hs⟩ := h
  subst old'
  subst new'
  subst site'
  rfl

noncomputable instance pivotalFibreFinite {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) : Finite (PivotalFibre n B) :=
  Finite.of_injective pivotalFibreKey pivotalFibreKey_injective

/-- **Exact disjointness from old/new-key separation.** -/
theorem PivotalFibre.disjoint_of_event_keys {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} {ι : Type*}
    (f : ι → PivotalFibre n B) (A : NonnegativeTorusHeight n → Prop)
    (hold : ∀ i, ¬ A (f i).old) (hnew : ∀ i, A (f i).new)
    (S : Finset ι) (hkeys : FibreKeyIndependent
      (fun i => (f i).old) (fun i => (f i).new) S)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (ξ : NonnegativeTorusHeight n) :
    ¬ ((f i).Mem ξ ∧ (f j).Mem ξ) := by
  intro hmem
  have hne : ¬ FibreKeyConflict (fun i => (f i).old) (fun i => (f i).new) i j :=
    hkeys i hi j hj hij
  rcases ((f i).mem_iff ξ).1 hmem.1 with hiold | hinew <;>
    rcases ((f j).mem_iff ξ).1 hmem.2 with hjold | hjnew
  · apply hne
    exact Or.inl (hiold.symm.trans hjold)
  · have hbad : A (f i).old := by rw [← hiold, hjnew]; exact hnew j
    exact hold i hbad
  · have hbad : A (f j).old := by rw [← hjold, hinew]; exact hnew i
    exact hold j hbad
  · apply hne
    exact Or.inr (hinew.symm.trans hjnew)

/-- Finite families which are pairwise disjoint and cover an event have
exactly additive zero-one mass. -/
lemma sum_fibreCount_eq_eventCount_of_exactCover
    {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {F : ι → Ω → Prop} {P : Ω → Prop}
    (hdisjoint : ∀ {i j}, i ≠ j → ∀ ω, F i ω → F j ω → False)
    (hsub : ∀ i ω, F i ω → P ω) (hcover : ∀ ω, P ω → ∃ i, F i ω) :
    (∑ i, finiteEventCount (F i)) = finiteEventCount P := by
  unfold finiteEventCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases h : ∃ i, F i ω
  · obtain ⟨i, hi⟩ := h
    rw [sum_fibreIndicator_eq_one hdisjoint hi]
    simp [hsub i ω hi]
  · have hnP : ¬ P ω := fun hP => h (hcover ω hP)
    push Not at h
    simp [h, hnP]

/-- All actual pivotal fibres making the transition from level `m` to level
`m + 1`.  The preceding-level property of the new branch follows by counter
monotonicity and is proved below rather than included redundantly. -/
abbrev CutArmCandidate (n : ℕ) [NeZero n] (B : Set (Vertex n))
    (seed : Lattice) (R r : ℝ) (m : ℕ) :=
  {f : PivotalFibre n B //
    AbsoluteCutArmTail seed R r m f.old ∧
      ¬ AbsoluteCutArmTail seed R r (m + 1) f.old ∧
      AbsoluteCutArmTail seed R r (m + 1) f.new}

noncomputable instance cutArmCandidateFinite {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    Finite (CutArmCandidate n B seed R r m) := inferInstance

noncomputable instance cutArmCandidateFintype {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) :
    Fintype (CutArmCandidate n B seed R r m) := Fintype.ofFinite _

/-- The actual unnormalized wired mass above one absolute inserted profile.
It is a sum over original signed zero-winding environments, not an unweighted
number of profiles. -/
def insertedProfileMass {n : ℕ} [NeZero n] (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) : ℝ :=
  finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
    positiveBoundaryAbsoluteHeight ω = ξ)

lemma insertedProfileMass_nonneg {n : ℕ} [NeZero n] (B : Set (Vertex n))
    (ξ : NonnegativeTorusHeight n) : 0 ≤ insertedProfileMass B ξ := by
  unfold insertedProfileMass finiteEventCount
  positivity

/-- On an old/next transition, the event mass in the exact fibre is exactly
its inserted-profile mass. -/
lemma insertedProfileMass_eq_eventMass {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (f : PivotalFibre n B)
    (A : NonnegativeTorusHeight n → Prop) (hold : ¬ A f.old) (hnew : A f.new) :
    insertedProfileMass B f.new = f.eventMass A := by
  unfold insertedProfileMass PivotalFibre.eventMass finiteEventCount
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases heq : positiveBoundaryAbsoluteHeight ω = f.new
  · have hm : f.Mem f.new := (f.mem_iff _).2 (Or.inr rfl)
    simp [heq, hm, hnew]
  · have hno : ¬ (f.Mem (positiveBoundaryAbsoluteHeight ω) ∧
        A (positiveBoundaryAbsoluteHeight ω)) := by
      intro h
      rcases (f.mem_iff _).1 h.1 with ho | hn
      · rw [ho] at h
        exact hold h.2
      · exact heq hn
    simp [heq, hno]

/-- The weight of a candidate is its actual inserted-profile wired mass. -/
def cutArmCandidateWeight {n : ℕ} [NeZero n] (B : Set (Vertex n))
    {seed : Lattice} {R r : ℝ} {m : ℕ}
    (f : CutArmCandidate n B seed R r m) : ℝ :=
  insertedProfileMass B f.1.new

/-- The exact finite conflict degree among every eligible transition. -/
noncomputable def cutArmConflictDegree {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (seed : Lattice) (R r : ℝ) (m : ℕ) : ℕ :=
  fibreConflictDegree (fun f : CutArmCandidate n B seed R r m => f.1.old)
    (fun f => f.1.new) Finset.univ

/-- Total candidate charge.  Different candidates with the same inserted
profile are deliberately counted with multiplicity; after packing, inserted
profiles are distinct and the selected charge becomes an event probability. -/
def cutArmCandidateMass {n : ℕ} [NeZero n] (B : Set (Vertex n))
    (seed : Lattice) (R r : ℝ) (m : ℕ) : ℝ :=
  ∑ f : CutArmCandidate n B seed R r m, cutArmCandidateWeight B f

/-- Normalized candidate charge, with the same finite uniform normalization
as the wired-sector probabilities. -/
def cutArmCandidateCharge {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) : ℝ :=
  cutArmCandidateMass B seed R r m /
    (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)

/-- The literal absolute-profile event inserted by the selected matching. -/
def cutArmPackingInsertedEvent {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} {seed : Lattice} {R r : ℝ} {m : ℕ}
    (A : Finset (CutArmCandidate n B seed R r m))
    (ξ : NonnegativeTorusHeight n) : Prop :=
  ∃ f ∈ A, f.1.new = ξ

/-- Probability of the union of selected inserted profiles in the original
positively wired zero-winding torus law. -/
def cutArmPackingProbability {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ)
    (A : Finset (CutArmCandidate n B seed R r m)) : ℝ :=
  ∫ ω, (if cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)
    then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B

/-- **Canonical quantitative packing of every eligible cut-arm transition.**
There are no supplied candidate-family, coverage or bounded-degree premises.
The construction enumerates every transition, returns a nonempty packing when
one exists, charges all candidate inserted mass to at most `d` times the
selected inserted-event mass, and proves the selected event satisfies the
actual half-previous-level estimate.  Here `d = cutArmConflictDegree` is the
exact finite neighbourhood degree, so no scale-uniform constant is claimed. -/
theorem exists_cutArm_quantitative_packing {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    ∃ A : Finset (CutArmCandidate n B seed R r m),
      ((Finset.univ : Finset (CutArmCandidate n B seed R r m)) = ∅ ∨ A.Nonempty) ∧
      FibreKeyIndependent (fun f : CutArmCandidate n B seed R r m => f.1.old)
        (fun f => f.1.new) A ∧
      (∀ {i j}, i ∈ A → j ∈ A → i ≠ j → ∀ ξ,
        i.1.Mem ξ → j.1.Mem ξ → False) ∧
      cutArmCandidateCharge B seed R r m ≤
        (cutArmConflictDegree B seed R r m : ℝ) *
          cutArmPackingProbability B seed R r m A ∧
      2 * cutArmPackingProbability B seed R r m A ≤
        cutArmProbability B seed R r m := by
  classical
  let old : CutArmCandidate n B seed R r m → NonnegativeTorusHeight n := fun f => f.1.old
  let new : CutArmCandidate n B seed R r m → NonnegativeTorusHeight n := fun f => f.1.new
  let w : CutArmCandidate n B seed R r m → ℝ := cutArmCandidateWeight B
  have hw : ∀ f, 0 ≤ w f := fun f => insertedProfileMass_nonneg B f.1.new
  obtain ⟨A, _hAuniv, hkeys, hAne, hmass⟩ :=
    exists_fibreKey_packing_degree old new w hw
      (Finset.univ : Finset (CutArmCandidate n B seed R r m))
  let I := {f : CutArmCandidate n B seed R r m // f ∈ A}
  letI : Fintype I := Fintype.ofFinite _
  let g : I → PivotalFibre n B := fun i => i.1.1
  have hdisF : ∀ {i j : I}, i ≠ j →
      ∀ (ω : PositiveBoundaryZeroWindingEnvironment n B),
      (g i).Mem (positiveBoundaryAbsoluteHeight ω) →
      (g j).Mem (positiveBoundaryAbsoluteHeight ω) → False := by
    intro i j hij ω hi hj
    have hd := PivotalFibre.disjoint_of_event_keys
      (fun f : CutArmCandidate n B seed R r m => f.1)
      (AbsoluteCutArmTail seed R r (m + 1))
      (fun f => f.2.2.1) (fun f => f.2.2.2) A hkeys
      i.2 j.2 (fun heq => hij (Subtype.ext heq))
      (positiveBoundaryAbsoluteHeight ω)
    exact hd ⟨hi, hj⟩
  have hprev : (∑ f ∈ A, f.1.mass) ≤ finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)) := by
    have hprevF : ∀ i (ω : PositiveBoundaryZeroWindingEnvironment n B),
        (g i).Mem (positiveBoundaryAbsoluteHeight ω) →
          AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω) := by
      intro i ω hi
      rcases ((g i).mem_iff _).1 hi with ho | hn
      · rw [ho]
        exact i.1.2.1
      · rw [hn]
        exact le_trans (Nat.le_succ m) i.1.2.2.2
    have hs := sum_fibreCount_le_eventCount
      (F := fun i ω => (g i).Mem (positiveBoundaryAbsoluteHeight ω))
      (P := fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω))
      hdisF hprevF
    change (∑ f ∈ A, f.1.mass) ≤ finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω))
    rw [Finset.sum_subtype A (fun _ => Iff.rfl) (fun f => f.1.mass)]
    exact hs
  have hlocal : ∀ f ∈ A, w f ≤ (1 : ℝ) / 2 * f.1.mass := by
    intro f _hf
    change insertedProfileMass B f.1.new ≤ (1 : ℝ) / 2 * f.1.mass
    rw [insertedProfileMass_eq_eventMass f.1
      (AbsoluteCutArmTail seed R r (m + 1)) f.2.2.1 f.2.2.2]
    exact f.1.eventMass_le_half_mass
      (AbsoluteCutArmTail seed R r (m + 1)) f.2.2.1 f.2.2.2
  have htwo : 2 * (∑ f ∈ A, w f) ≤ finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)) := by
    calc
      2 * (∑ f ∈ A, w f) = ∑ f ∈ A, 2 * w f := by rw [Finset.mul_sum]
      _ ≤ ∑ f ∈ A, f.1.mass := by
        apply Finset.sum_le_sum
        intro f hf
        linarith [hlocal f hf]
      _ ≤ _ := hprev
  have hdisNew : ∀ {i j : I}, i ≠ j →
      ∀ (ω : PositiveBoundaryZeroWindingEnvironment n B),
        positiveBoundaryAbsoluteHeight ω = (g i).new →
        positiveBoundaryAbsoluteHeight ω = (g j).new → False := by
    intro i j hij ω hi hj
    have heq : (g i).new = (g j).new := hi.symm.trans hj
    have hc : FibreKeyConflict old new i.1 j.1 := Or.inr heq
    exact hkeys i.1 i.2 j.1 j.2 (fun heq' => hij (Subtype.ext heq')) hc
  have hcover := sum_fibreCount_eq_eventCount_of_exactCover
    (F := fun i (ω : PositiveBoundaryZeroWindingEnvironment n B) =>
      positiveBoundaryAbsoluteHeight ω = (g i).new)
    (P := fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      ∃ i : I, positiveBoundaryAbsoluteHeight ω = (g i).new)
    hdisNew (fun _ _ h => ⟨_, h⟩) (fun _ h => h)
  have hcountI : (∑ i : I, w i.1) = finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        ∃ i : I, positiveBoundaryAbsoluteHeight ω = (g i).new) := by
    simpa only [w, cutArmCandidateWeight, insertedProfileMass, g] using hcover
  have hcountA : (∑ f ∈ A, w f) = finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) := by
    calc
      (∑ f ∈ A, w f) = ∑ i : I, w i.1 :=
        Finset.sum_subtype A (fun _ => Iff.rfl) w
      _ = finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          ∃ i : I, positiveBoundaryAbsoluteHeight ω = (g i).new) := hcountI
      _ = _ := by
        apply congrArg finiteEventCount
        funext ω
        apply propext
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i.1, i.2, hi.symm⟩
        · rintro ⟨f, hf, heq⟩
          exact ⟨⟨f, hf⟩, heq.symm⟩
  have hmassCount : cutArmCandidateMass B seed R r m ≤
      (cutArmConflictDegree B seed R r m : ℝ) * finiteEventCount
        (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) := by
    rw [← hcountA]
    simpa only [cutArmCandidateMass, cutArmCandidateWeight, w,
      cutArmConflictDegree, old, new] using hmass
  have htwoCount : 2 * finiteEventCount
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) ≤
      finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
        AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)) := by
    rw [← hcountA]
    exact htwo
  have hcard : (0 : ℝ) < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment n B))
  refine ⟨A, hAne, hkeys, ?_, ?_, ?_⟩
  · intro i j hi hj hij ξ hmi hmj
    exact (PivotalFibre.disjoint_of_event_keys
      (fun f : CutArmCandidate n B seed R r m => f.1)
      (AbsoluteCutArmTail seed R r (m + 1))
      (fun f => f.2.2.1) (fun f => f.2.2.2) A hkeys hi hj hij ξ) ⟨hmi, hmj⟩
  · rw [cutArmCandidateCharge, cutArmPackingProbability,
      integral_wired_indicator_eq_count_div_card]
    calc
      cutArmCandidateMass B seed R r m /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) ≤
          ((cutArmConflictDegree B seed R r m : ℝ) * finiteEventCount
            (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
              cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω))) /
            (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) :=
        div_le_div_of_nonneg_right hmassCount hcard.le
      _ = (cutArmConflictDegree B seed R r m : ℝ) * (finiteEventCount
          (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
            cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) := by ring
  · rw [cutArmPackingProbability, cutArmProbability,
      integral_wired_indicator_eq_count_div_card,
      integral_wired_indicator_eq_count_div_card]
    calc
      2 * (finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
          cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω)) /
        (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ)) =
          (2 * finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
            cutArmPackingInsertedEvent A (positiveBoundaryAbsoluteHeight ω))) /
          (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right htwoCount hcard.le

/-- **Explicit consumed probability step.**  The total normalized candidate
charge satisfies the same previous-level arm bound with the exact finite
conflict-degree loss.  If the future geometric input bounds
`cutArmConflictDegree` uniformly, this is uniform; the present theorem does
not assert such a bound, iterative coverage, an arm exponent, `thm:main`, or
`qip`. -/
theorem two_mul_cutArmCandidateCharge_le_degree_mul_probability
    {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    2 * cutArmCandidateCharge B seed R r m ≤
      (cutArmConflictDegree B seed R r m : ℝ) * cutArmProbability B seed R r m := by
  obtain ⟨A, _hne, _hkeys, _hdis, hmass, hlocal⟩ :=
    exists_cutArm_quantitative_packing B seed R r m
  calc
    2 * cutArmCandidateCharge B seed R r m ≤
        2 * ((cutArmConflictDegree B seed R r m : ℝ) *
          cutArmPackingProbability B seed R r m A) :=
      mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = (cutArmConflictDegree B seed R r m : ℝ) *
        (2 * cutArmPackingProbability B seed R r m A) := by ring
    _ ≤ (cutArmConflictDegree B seed R r m : ℝ) * cutArmProbability B seed R r m :=
      mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg _)

end
end SquareIce.TorusLimit
