import SquareIce.Probability.RaySpinkaMaximalEvenDomain

set_option warningAsError true
set_option maxHeartbeats 1200000

/-! The finite outside-in search for the largest admissible domain. Only
observed boundary vertices enter the compatibility predicate. Each query
is new, is in the permitted boundary set, and lies outside the strict
interior of every actual admissible domain. -/

namespace SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce SquareIce.RaySpinka FiniteAlternating
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {F : Finset V} {root a : V}

/-- `P` prescribes the allowed locations of the boundary; `good` is the
property being observed (exact zero, or zero modulo six). -/
def Compatible (P good : V → Prop) (S : Finset V) (v : V) : Prop :=
  P v ∧ (v ∈ S → good v)

lemma actual_compatible {P good : V → Prop} (S : Finset V) {E : Finset V}
    (h : Admissible F root (fun v => P v ∧ good v) E) :
    Admissible F root (Compatible P good S) E := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro v hv
  have hp := h.2.2.2 v hv
  exact ⟨hp.1,hp.2.1,fun _ => hp.2.2⟩

lemma compatible_antitone {P good : V → Prop} {S T : Finset V}
    (hST : S ⊆ T) {E : Finset V}
    (h : Admissible F root (Compatible P good T) E) :
    Admissible F root (Compatible P good S) E := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro v hv
  have hp := h.2.2.2 v hv
  exact ⟨hp.1,hp.2.1,fun hs => hp.2.2 (hST hs)⟩

private def largestWith (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (Q : V → Prop) : Option (Finset V) :=
  if h : ∃ E, Admissible F root Q E then
    some (Classical.choose (exists_largest hF ha h))
  else none

/-- No query if no compatible domain exists; otherwise the unique inclusion
maximum. -/
def largestPossible (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) (S : Finset V) : Option (Finset V) :=
  largestWith hF ha root (Compatible P good S)

lemma largestPossible_none_iff (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) (S : Finset V) :
    largestPossible hF ha root P good S = none ↔
      ¬ ∃ E, Admissible F root (Compatible P good S) E := by
  by_cases h : ∃ E, Admissible F root (Compatible P good S) E <;>
    simp [largestPossible,largestWith,h]

lemma largestPossible_some (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    {P good : V → Prop} {S E : Finset V}
    (h : largestPossible hF ha root P good S = some E) :
    Admissible F root (Compatible P good S) E ∧
      ∀ G, Admissible F root (Compatible P good S) G → G ⊆ E := by
  by_cases hn : ∃ G, Admissible F root (Compatible P good S) G
  · have hchoose : Classical.choose (exists_largest hF ha hn) = E := by
      simpa [largestPossible,largestWith,hn] using h
    rw [← hchoose]
    exact Classical.choose_spec (exists_largest hF ha hn)
  · simp [largestPossible,largestWith,hn] at h

/-- The selector depends on the actually observed values, not on unobserved
heights. -/
theorem largestPossible_congr (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good good' : V → Prop) (S : Finset V)
    (h : ∀ v ∈ S, good v ↔ good' v) :
    largestPossible hF ha root P good S = largestPossible hF ha root P good' S := by
  have heq : Compatible P good S = Compatible P good' S := by
    funext v
    apply propext
    constructor <;> rintro ⟨hp,hg⟩ <;> refine ⟨hp,?_⟩
    · exact fun hv => (h v hv).mp (hg hv)
    · exact fun hv => (h v hv).mpr (hg hv)
  exact congrArg (largestWith hF ha root) heq

/-- Every boundary point of a compatible domain which is already observed
satisfies the desired condition. -/
lemma actual_of_boundary_observed {P good : V → Prop} {S E : Finset V}
    (hE : Admissible F root (Compatible P good S) E) (hbd : bd E ⊆ S) :
    Admissible F root (fun v => P v ∧ good v) E := by
  refine ⟨hE.1,hE.2.1,hE.2.2.1,?_⟩
  intro v hv
  have hp := hE.2.2.2 v hv
  exact ⟨hp.1,hp.2.1,hp.2.2 (hbd hv)⟩

/-- When all boundary points have been observed, the returned domain is
already the largest actual admissible domain. -/
theorem largestPossible_correct (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    {P good : V → Prop} {S E : Finset V}
    (h : largestPossible hF ha root P good S = some E) (hbd : bd E ⊆ S) :
    Admissible F root (fun v => P v ∧ good v) E ∧
      ∀ G, Admissible F root (fun v => P v ∧ good v) G → G ⊆ E := by
  obtain ⟨hE,hm⟩ := largestPossible_some hF ha h
  exact ⟨actual_of_boundary_observed hE hbd,fun G hG => hm G (actual_compatible S hG)⟩

/-- A query is in the cap, permitted, and outside the strict interior of
every actual admissible domain. -/
theorem query_spec (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    {P good : V → Prop} {S E : Finset V}
    (h : largestPossible hF ha root P good S = some E) {v : V}
    (hv : v ∈ bd E) : v ∈ F ∧ P v ∧
      ∀ G, Admissible F root (fun w => P w ∧ good w) G → v ∉ G ∨ v ∈ bd G := by
  obtain ⟨hE,hm⟩ := largestPossible_some hF ha h
  exact ⟨hE.1 (bd_subset E hv),(hE.2.2.2 v hv).2.1,
    fun G hG => query_preserves_interior (hm G (actual_compatible S hG)) hv⟩

/-- The number of as yet unobserved vertices strictly decreases at every
query. -/
lemma unobserved_card_decrease {F S : Finset V} {v : V}
    (hv : v ∈ F) (hs : v ∉ S) : (F \ insert v S).card < (F \ S).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro w hw
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
      fun hs' => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hs')⟩
  · intro heq
    have hmem : v ∈ F \ S := Finset.mem_sdiff.mpr ⟨hv,hs⟩
    have hbad : v ∈ F \ insert v S := heq.symm ▸ hmem
    exact (Finset.mem_sdiff.mp hbad).2 (Finset.mem_insert_self _ _)

/-- A complete answer consists of the retained observations and an optional
largest domain. The search has finite fuel equal to the number of unobserved
vertices plus one; a query only reveals one vertex. -/
def search (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) : ℕ → Finset V → Finset V × Option (Finset V)
  | 0, S => (S,none)
  | n+1, S =>
    match largestPossible hF ha root P good S with
    | none => (S,none)
    | some E =>
      if h : (bd E \ S).Nonempty then
        search hF ha root P good n (insert (Classical.choose h) S)
      else (S,some E)

/-- The terminal answer is exact, and every new query preserves the strict
interior of every actual admissible domain. -/
theorem search_spec (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) (n : ℕ) (S : Finset V)
    (hfuel : (F \ S).card < n) :
    let out := search hF ha root P good n S
    S ⊆ out.1 ∧
    (∀ v ∈ out.1, v ∉ S → P v ∧
      ∀ G, Admissible F root (fun w => P w ∧ good w) G → v ∉ G ∨ v ∈ bd G) ∧
    match out.2 with
    | none => ¬ ∃ E, Admissible F root (fun v => P v ∧ good v) E
    | some E => bd E ⊆ out.1 ∧ Admissible F root (fun v => P v ∧ good v) E ∧
        ∀ G, Admissible F root (fun v => P v ∧ good v) G → G ⊆ E := by
  induction n generalizing S with
  | zero => omega
  | succ n ih =>
    cases hsel : largestPossible hF ha root P good S with
    | none =>
      simp only [search,hsel]
      refine ⟨fun _ hv => hv,fun v hv hn => (hn hv).elim,?_⟩
      intro hactual
      obtain ⟨E,hE⟩ := hactual
      exact (largestPossible_none_iff hF ha root P good S).mp hsel
        ⟨E,actual_compatible S hE⟩
    | some E =>
      by_cases h : (bd E \ S).Nonempty
      · let v := Classical.choose h
        have hv := Finset.mem_sdiff.mp (Classical.choose_spec h)
        obtain ⟨hvF,hP,hout⟩ := query_spec hF ha hsel hv.1
        have hdecr := unobserved_card_decrease hvF hv.2
        change (F \ insert v S).card < (F \ S).card at hdecr
        have hnext : (F \ insert v S).card < n := by omega
        have hi := ih (insert v S) hnext
        simp only [search,hsel,dif_pos h]
        change S ⊆ (search hF ha root P good n (insert v S)).1 ∧ _
        refine ⟨fun w hw => hi.1 (Finset.mem_insert_of_mem hw),?_,hi.2.2⟩
        intro w hw hn
        by_cases he : w = v
        · subst w
          exact ⟨hP,hout⟩
        · exact hi.2.1 w hw (by simp [he,hn])
      · have hbd : bd E ⊆ S := by
          intro v hv
          by_contra hn
          exact h ⟨v,Finset.mem_sdiff.mpr ⟨hv,hn⟩⟩
        simp only [search,hsel,dif_neg h]
        obtain ⟨hE,hm⟩ := largestPossible_correct hF ha hsel hbd
        exact ⟨fun _ hv => hv,fun v hv hn => (hn hv).elim,hbd,hE,hm⟩

/-- If the permitted boundary avoids a connected set containing the target,
that whole set is in the strict interior of every actual admissible domain.
The proof follows a path from the target: the first exit would put a protected
vertex on the internal boundary. -/
theorem protected_subset_of_admissible {F I E : Finset V} {root : V}
    {P : V → Prop} (hI : VertexConnected (I : Set V)) (hr : root ∈ I)
    (hP : ∀ v, P v → v ∉ I) (hE : Admissible F root P E) :
    I ⊆ E ∧ Disjoint I (bd E) := by
  have hsub : I ⊆ E := by
    intro v hv
    have p := hI.2 root hr v hv
    induction p with
    | refl => exact hE.2.1
    | @tail x y _hxy hyv ih =>
      by_contra hy
      have hxbd : x ∈ bd E := mem_bd_iff.mpr ⟨ih hyv.2.1, y, hy, hyv.1⟩
      exact hP x (hE.2.2.2 x hxbd).2 hyv.2.1
  refine ⟨hsub, ?_⟩
  rw [Finset.disjoint_left]
  intro v hvI hvbd
  exact hP v (hE.2.2.2 v hvbd).2 hvI

/-- A protected set disjoint from the initial observations remains completely
unobserved by the finite search.  Unlike a successful-terminal-domain
statement, this also holds when no compatible or actual candidate exists. -/
theorem search_observations_disjoint (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) (n : ℕ) (S I : Finset V)
    (hfuel : (F \ S).card < n) (hP : ∀ v, P v → v ∉ I)
    (hIS : Disjoint I S) :
    Disjoint I (search hF ha root P good n S).1 := by
  have hs := search_spec hF ha root P good n S hfuel
  rw [Finset.disjoint_left]
  intro v hvI hvout
  by_cases hvS : v ∈ S
  · exact Finset.disjoint_left.mp hIS hvI hvS
  · exact hP v (hs.2.1 v hvout hvS).1 hvI

end
end SquareIce.RaySpinka.MaximalEvenDomain
