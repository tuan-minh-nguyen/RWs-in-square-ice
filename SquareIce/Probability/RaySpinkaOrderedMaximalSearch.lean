import SquareIce.Probability.RaySpinkaMaximalDomainSearch
import SquareIce.Probability.RaySpinkaExactObservationRecursion

set_option warningAsError true
set_option maxHeartbeats 2400000

/-! Finite ordered exploration of the maximal admissible even domain.
The next queried vertex is selected from the recorded observations. We use
only the two exact conditional marginal laws, rather than conditioning a
previously sampled globally ordered pair. -/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.ExactAbsoluteObservation

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)]
local notation "History" => OrderedObservationState D M

/-- The actually observed vertices in the finite cap. -/
def observedIn (F : Finset V) (s : History) : Finset V :=
  F.filter fun v => ∃ hv : v ∈ D, (⟨v,hv⟩ : D) ∈ s.observed

lemma mem_observedIn {F : Finset V} {s : History} {v : V} (hv : v ∈ D) :
    v ∈ observedIn F s ↔ v ∈ F ∧ (⟨v,hv⟩ : D) ∈ s.observed := by
  simp only [observedIn,Finset.mem_filter]
  constructor
  · rintro ⟨hF,hv',hs⟩
    exact ⟨hF,hs⟩
  · rintro ⟨hF,hs⟩
    exact ⟨hF,hv,hs⟩

/-- An arbitrary value away from the ambient domain is never queried. -/
def highGood (p : ℤ → Prop) (s : History) (v : V) : Prop :=
  if hv : v ∈ D then p (s.high ⟨v,hv⟩) else False

lemma highGood_congr {p : ℤ → Prop} {s t : History} {F : Finset V}
    (h : ∀ v ∈ s.observed, s.high v = t.high v) :
    ∀ v ∈ observedIn F s, highGood p s v ↔ highGood p t v := by
  intro v hv
  obtain ⟨_,hd,hs⟩ := Finset.mem_filter.mp hv
  simp only [highGood,dif_pos hd,h _ hs]

/-- The selected candidate depends only on the history. -/
def possible (F : Finset V) (hF : FiniteSimplyConnected F) (a root : V)
    (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop) (s : History) : Option (Finset V) :=
  largestPossible hF ha root P (highGood p s) (observedIn F s)

/-- Select an unobserved boundary vertex, or stop. -/
def nextSite (F : Finset V) (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : History) : Option D :=
  match hs : possible F hF a root ha P p s with
  | none => none
  | some E => if hb : (bd E \ observedIn F s).Nonempty then
      let v := Classical.choose hb
      have hv := (Finset.mem_sdiff.mp (Classical.choose_spec hb)).1
      have hE := (largestPossible_some hF ha hs).1
      some ⟨v,hFD v (hE.1 (bd_subset E hv))⟩
    else none

lemma nextSite_some_spec {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : History) {v : D}
    (hv : nextSite F hFD hF a root ha P p s = some v) :
    v.1 ∈ F ∧ v ∉ s.observed ∧ ∃ E,
      possible F hF a root ha P p s = some E ∧ v.1 ∈ bd E := by
  unfold nextSite at hv
  split at hv
  · contradiction
  · rename_i E hE
    split at hv
    · rename_i hb
      simp only [Option.some.injEq] at hv
      subst v
      have hmem := Finset.mem_sdiff.mp (Classical.choose_spec hb)
      have he := (largestPossible_some hF ha hE).1
      have hcap := he.1 (bd_subset E hmem.1)
      exact ⟨hcap, fun h => hmem.2 ((mem_observedIn (hFD _ hcap)).2 ⟨hcap,h⟩),
        E,hE,hmem.1⟩
    · contradiction

lemma nextSite_none_boundary {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : History) {E : Finset V}
    (hs : nextSite F hFD hF a root ha P p s = none)
    (hE : possible F hF a root ha P p s = some E) : bd E ⊆ observedIn F s := by
  unfold nextSite at hs
  split at hs
  · rename_i hn
    rw [hE] at hn
    contradiction
  · rename_i G hg
    have heq := Option.some.inj (hg.symm.trans hE)
    subst G
    split at hs
    · contradiction
    · rename_i hb
      intro v hv
      by_contra hn
      exact hb ⟨v,Finset.mem_sdiff.mpr ⟨hv,hn⟩⟩

/-- Every charged observation retains the old observations and inserts the
new vertex. The values outside the observed set are immaterial. -/
lemma advance_support_spec (s : History) (v : D) (hv : v ∉ s.observed)
    {t : History} (ht : t ∈ (s.advance v hv).support) :
    t.observed = insert v s.observed ∧
    (∀ w ∈ s.observed, t.low w = s.low w ∧ t.high w = s.high w) := by
  rw [OrderedObservationState.advance] at ht
  obtain ⟨z,hz,heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  simp only [dif_pos hz] at heq
  subst t
  refine ⟨rfl,?_⟩
  intro w hw
  have hn : w ≠ v := fun h => hv (h ▸ hw)
  change Function.update s.low v z.1.1 w = s.low w ∧
    Function.update s.high v z.2.1 w = s.high w
  simp [Function.update_of_ne hn]

lemma observedIn_advance {F : Finset V} (s : History) (v : D)
    (hvF : v.1 ∈ F) (hv : v ∉ s.observed) {t : History}
    (ht : t ∈ (s.advance v hv).support) :
    observedIn F t = insert v.1 (observedIn F s) := by
  have h := (advance_support_spec s v hv ht).1
  ext w
  by_cases hw : w ∈ D
  · rw [mem_observedIn hw,Finset.mem_insert,mem_observedIn hw,h]
    change (w ∈ F ∧ ((⟨w,hw⟩ : D) = v ∨ (⟨w,hw⟩ : D) ∈ s.observed)) ↔
      w = v.1 ∨ (w ∈ F ∧ (⟨w,hw⟩ : D) ∈ s.observed)
    constructor
    · rintro ⟨hf,he | ho⟩
      · exact Or.inl (congrArg Subtype.val he)
      · exact Or.inr ⟨hf,ho⟩
    · rintro (he | ⟨hf,ho⟩)
      · subst w
        exact ⟨hvF,Or.inl rfl⟩
      · exact ⟨hf,Or.inr ho⟩
  · have hn : w ≠ v.1 := fun he => hw (he.symm ▸ v.2)
    simp [observedIn,hw,hn]

/-- The finite exploration uses the original one-vertex transition at every
stage, including the exact marginal posterior laws. -/
def explore (choose : History → Option D) : ℕ → History → PMF History
  | 0,s => PMF.pure s
  | n+1,s => (s.step choose).bind (explore choose n)

theorem explore_bind_low (choose : History → Option D) (n : ℕ) (s : History) :
    (explore choose n s).bind OrderedObservationState.lowLaw = s.lowLaw := by
  induction n generalizing s with
  | zero => exact PMF.pure_bind _ _
  | succ n ih =>
    rw [explore,PMF.bind_bind]
    simp_rw [ih]
    exact OrderedObservationState.step_bind_lowLaw choose s

theorem explore_bind_high (choose : History → Option D) (n : ℕ) (s : History) :
    (explore choose n s).bind OrderedObservationState.highLaw = s.highLaw := by
  induction n generalizing s with
  | zero => exact PMF.pure_bind _ _
  | succ n ih =>
    rw [explore,PMF.bind_bind]
    simp_rw [ih]
    exact OrderedObservationState.step_bind_highLaw choose s

lemma explore_of_stopped (choose : History → Option D) (s : History)
    (hs : choose s = none) (n : ℕ) : explore choose n s = PMF.pure s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [explore,OrderedObservationState.step,hs,PMF.pure_bind,ih]

/-- At most one more than the number of unobserved cap vertices is sufficient
for termination on every charged history. -/
theorem explore_terminal {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ) (s : History)
    (hn : (F \ observedIn F s).card < n) {t : History}
    (ht : t ∈ (explore (nextSite F hFD hF a root ha P p) n s).support) :
    nextSite F hFD hF a root ha P p t = none := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    let choose : History → Option D := nextSite F hFD hF a root ha P p
    cases hq : choose s with
    | none =>
      rw [explore_of_stopped choose s hq] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact hq
    | some v =>
      obtain ⟨hvF,hv,_⟩ := nextSite_some_spec hFD hF a root ha P p s hq
      dsimp only [choose] at hq
      simp only [explore,OrderedObservationState.step,hq,dif_pos hv] at ht
      obtain ⟨u,hu,hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      have he := observedIn_advance s v hvF hv hu
      have hno : v.1 ∉ observedIn F s := fun hm => hv ((mem_observedIn v.2).1 hm).2
      have hd := unobserved_card_decrease hvF hno
      rw [← he] at hd
      exact ih (s := u) (t := t) (by omega) hut

/-- On a stopped history, every completion of the high observations has the
same answer, and the answer is the largest actual admissible domain. -/
theorem terminal_correct {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (s : History) (good : V → Prop)
    (hs : nextSite F hFD hF a root ha P p s = none)
    (hgood : ∀ v ∈ observedIn F s, highGood p s v ↔ good v) :
    match possible F hF a root ha P p s with
    | none => ¬ ∃ E, Admissible F root (fun v => P v ∧ good v) E
    | some E => bd E ⊆ observedIn F s ∧
        Admissible F root (fun v => P v ∧ good v) E ∧
        ∀ G, Admissible F root (fun v => P v ∧ good v) G → G ⊆ E := by
  have heq := largestPossible_congr hF ha root P (highGood p s) good
    (observedIn F s) hgood
  cases hsel : possible F hF a root ha P p s with
  | none =>
    have hnone : largestPossible hF ha root P good (observedIn F s) = none :=
      heq.symm.trans hsel
    intro h
    obtain ⟨E,hE⟩ := h
    exact (largestPossible_none_iff hF ha root P good (observedIn F s)).mp hnone
      ⟨E,actual_compatible _ hE⟩
  | some E =>
    have hbd := nextSite_none_boundary hFD hF a root ha P p s hs hsel
    have hsome : largestPossible hF ha root P good (observedIn F s) = some E :=
      heq.symm.trans hsel
    exact ⟨hbd,largestPossible_correct hF ha hsome hbd⟩

/-- A single observation or a stopped step retains every previously observed
value of both configurations. -/
lemma step_retains (choose : History → Option D) (s : History) {t : History}
    (ht : t ∈ (s.step choose).support) :
    s.observed ⊆ t.observed ∧
      ∀ v ∈ s.observed, t.low v = s.low v ∧ t.high v = s.high v := by
  cases hq : choose s with
  | none =>
    rw [OrderedObservationState.step,hq] at ht
    have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact ⟨fun _ h => h,fun _ _ => ⟨rfl,rfl⟩⟩
  | some v =>
    by_cases hv : v ∉ s.observed
    · simp only [OrderedObservationState.step,hq,dif_pos hv] at ht
      obtain ⟨heq,hvals⟩ := advance_support_spec s v hv ht
      refine ⟨?_,hvals⟩
      intro w hw
      rw [heq]
      exact Or.inr hw
    · simp only [OrderedObservationState.step,hq,dif_neg hv] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact ⟨fun _ h => h,fun _ _ => ⟨rfl,rfl⟩⟩

lemma explore_retains (choose : History → Option D) (n : ℕ) (s : History)
    {t : History} (ht : t ∈ (explore choose n s).support) :
    s.observed ⊆ t.observed ∧
      ∀ v ∈ s.observed, t.low v = s.low v ∧ t.high v = s.high v := by
  induction n generalizing s t with
  | zero =>
    change t ∈ (PMF.pure s).support at ht
    have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    exact ⟨fun _ h => h,fun _ _ => ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [explore] at ht
    obtain ⟨u,hu,hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨hs,hvals⟩ := step_retains choose s hu
    obtain ⟨ht,hvals'⟩ := ih (s := u) (t := t) hut
    refine ⟨hs.trans ht,?_⟩
    intro v hv
    exact ⟨(hvals' v (hs hv)).1.trans (hvals v hv).1,
      (hvals' v (hs hv)).2.trans (hvals v hv).2⟩

lemma observedIn_mono {F : Finset V} {s t : History}
    (h : s.observed ⊆ t.observed) : observedIn F s ⊆ observedIn F t := by
  intro v hv
  obtain ⟨hf,hd,hs⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hf,hd,h hs⟩

/-- On every charged history, no new observation enters the strict interior
of a domain admissible for any completion of the terminal observations.
This includes unsuccessful exact-zero attempts: every new query satisfies P. -/
theorem explore_protects_actual_domain {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (n : ℕ) (s : History)
    {t : History} (ht : t ∈ (explore (nextSite F hFD hF a root ha P p) n s).support)
    (good : V → Prop) (hgood : ∀ v ∈ observedIn F t, highGood p t v ↔ good v) :
    ∀ w ∈ observedIn F t, w ∉ observedIn F s → P w ∧
      ∀ G, Admissible F root (fun v => P v ∧ good v) G → w ∉ G ∨ w ∈ bd G := by
  induction n generalizing s t with
  | zero =>
    change t ∈ (PMF.pure s).support at ht
    have he := (PMF.mem_support_pure_iff _ _).mp ht
    subst t
    intro w hw hn
    exact (hn hw).elim
  | succ n ih =>
    let choose : History → Option D := nextSite F hFD hF a root ha P p
    cases hq : choose s with
    | none =>
      rw [explore_of_stopped choose s hq] at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      intro w hw hn
      exact (hn hw).elim
    | some v =>
      obtain ⟨hvF,hv,E,hE,hvbd⟩ := nextSite_some_spec hFD hF a root ha P p s hq
      dsimp only [choose] at hq
      simp only [explore,OrderedObservationState.step,hq,dif_pos hv] at ht
      obtain ⟨u,hu,hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
      obtain ⟨hueq,hvals⟩ := advance_support_spec s v hv hu
      have hst : s.observed ⊆ u.observed := by
        intro z hz
        rw [hueq]
        exact Or.inr hz
      obtain ⟨hutsub,hutvals⟩ := explore_retains choose n u hut
      have hgoodu : ∀ z ∈ observedIn F u, highGood p u z ↔ good z := by
        intro z hz
        have hc := highGood_congr (F := F) (p := p)
          (s := u) (t := t) (fun x hx => (hutvals x hx).2.symm) z hz
        exact hc.trans (hgood z (observedIn_mono hutsub hz))
      have hgoods : ∀ z ∈ observedIn F s, highGood p s z ↔ good z := by
        intro z hz
        have hc := highGood_congr (F := F) (p := p)
          (s := s) (t := u) (fun x hx => (hvals x hx).2.symm) z hz
        exact hc.trans (hgoodu z (observedIn_mono hst hz))
      intro w hw hnot
      by_cases hwu : w ∈ observedIn F u
      · have heq := observedIn_advance s v hvF hv hu
        rw [heq,Finset.mem_insert] at hwu
        rcases hwu with he | ho
        · subst w
          have hsel := (largestPossible_some hF ha hE)
          refine ⟨(hsel.1.2.2.2 v.1 hvbd).2.1,?_⟩
          intro G hG
          have hG' : Admissible F root (Compatible P (highGood p s) (observedIn F s)) G := by
            refine ⟨hG.1,hG.2.1,hG.2.2.1,?_⟩
            intro z hz
            have h := hG.2.2.2 z hz
            exact ⟨h.1,h.2.1,fun hs => (hgoods z hs).mpr h.2.2⟩
          exact query_preserves_interior (hsel.2 G hG') hvbd
        · exact (hnot ho).elim
      · exact ih (s := u) (t := t) hut hgood w hw hwu

/-- The normalized absolute observation of a complete ambient height. -/
def completionGood (p : ℤ → Prop) (x : AmbientSigned (D := D) (M := M))
    (v : V) : Prop :=
  if hv : v ∈ D then p (|x.1.1 ⟨v,hv⟩|) else False

lemma highLaw_observation (s : History) {x : AmbientSigned (D := D) (M := M)}
    (hx : x ∈ s.highLaw.support) : ∀ v ∈ s.observed, |x.1.1 v| = s.high v := by
  let _ := s.high_nonempty
  change x ∈ ((PMF.uniformOfFintype (ObservedFibre (M := M) s.observed s.high)).map
    Subtype.val).support at hx
  obtain ⟨y,_,hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  subst x
  intro v hv
  exact y.2 v hv

lemma lowLaw_observation (s : History) {x : AmbientSigned (D := D) (M := M)}
    (hx : x ∈ s.lowLaw.support) : ∀ v ∈ s.observed, |x.1.1 v| = s.low v := by
  let _ := s.low_nonempty
  change x ∈ ((PMF.uniformOfFintype (ObservedFibre (M := M) s.observed s.low)).map
    Subtype.val).support at hx
  obtain ⟨y,_,hy⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  subst x
  intro v hv
  exact y.2 v hv

lemma highGood_of_completion {F : Finset V} (p : ℤ → Prop) (s : History)
    {x : AmbientSigned (D := D) (M := M)} (hx : x ∈ s.highLaw.support) :
    ∀ v ∈ observedIn F s, highGood p s v ↔ completionGood p x v := by
  intro v hv
  obtain ⟨_,hd,hs⟩ := Finset.mem_filter.mp hv
  simp only [highGood,completionGood,dif_pos hd,highLaw_observation s hx _ hs]

/-- The literal boundary values in a successful exact-zero search agree,
for every pair sampled from the two charged terminal posterior laws. -/
theorem common_zero_boundary {F : Finset V} (hFD : ∀ v ∈ F, v ∈ D)
    (hF : FiniteSimplyConnected F) (a root : V) (ha : a ∉ F)
    (P : V → Prop) (s : History) {E : Finset V}
    (hs : nextSite F hFD hF a root ha P (fun z => z = 0) s = none)
    (hE : possible F hF a root ha P (fun z => z = 0) s = some E)
    {x y : AmbientSigned (D := D) (M := M)}
    (hx : x ∈ s.lowLaw.support) (hy : y ∈ s.highLaw.support) :
    ∀ v : D, v.1 ∈ bd E → x.1.1 v = 0 ∧ y.1.1 v = 0 := by
  have hbd := nextSite_none_boundary hFD hF a root ha P (fun z => z = 0) s hs hE
  have h := (largestPossible_some hF ha hE).1
  intro v hv
  have hm := hbd hv
  have ho := ((mem_observedIn v.2).mp hm).2
  have hhigh := (h.2.2.2 v.1 hv).2.2 hm
  have hy0 : s.high v = 0 := by simpa [highGood,v.2] using hhigh
  have hly := s.ordered v ho
  rw [hy0] at hly
  have hxval := lowLaw_observation s hx v ho
  have hyval := highLaw_observation s hy v ho
  exact ⟨abs_eq_zero.mp (le_antisymm (by rw [hxval]; exact hly) (abs_nonneg _)),
    abs_eq_zero.mp (hyval.trans hy0)⟩

end
end SquareIce.RaySpinka.OrderedMaximalSearch
