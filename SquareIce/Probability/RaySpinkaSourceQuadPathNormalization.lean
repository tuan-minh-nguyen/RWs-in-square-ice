import SquareIce.Probability.RaySpinkaLevelTwoWinding

/-!
# Contact and loop normalization for source-quad crossing paths

Primary source: Duminil-Copin--Harel--Laslier--Raoufi--Ray,
`arXiv:1911.00092v2`, printed pages 7--8, Section 2.2 and Lemma 2.4(i).
The source allows paths which touch themselves and uses arcs of a fixed
non-self-crossing `×`-boundary circuit.  This module performs the purely
combinatorial normalization needed before the global planar arc-completion:
select the last contact with the starting arc and the first subsequent contact
with the target arc, and erase every repeated-vertex loop.

The normalized witness is a sublist with the same endpoints, and each of its
edges is literally an edge of the original witness.  Consequently its
`PathTrace` is contained in the original trace.  No planar complementarity,
Jordan arc-completion, or RSW statement is asserted here.  In particular,
vertex injectivity (`Nodup`) is not called geometric non-self-crossing for
star paths with axial two-steps.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PlanarDuality

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad

/-- An `IsInfix` pair is exactly a `Consecutive` ordered pair. -/
lemma isInfix_pair_iff_consecutive {V : Type*} {γ : List V} {u v : V} :
    [u, v] <:+: γ ↔ Consecutive γ u v := by
  constructor
  · rintro ⟨pre, post, h⟩
    exact ⟨pre, post, by simpa using h.symm⟩
  · rintro ⟨pre, post, h⟩
    exact ⟨pre, post, by simpa using h.symm⟩

/-- Selecting an infix/prefix/suffix path preserves geometric trace. -/
theorem pathTrace_subset_of_consecutive_imp {η γ : List Vertex}
    (h : ∀ {u v : Vertex}, Consecutive η u v → Consecutive γ u v) :
    PathTrace η ⊆ PathTrace γ := by
  rintro p ⟨u, v, huv, hp⟩
  exact ⟨u, v, h huv, hp⟩

/-- Loop erasure in a simple graph.  Besides being a vertex sublist, the
result uses only ordered edges occurring consecutively in the input list. -/
theorem exists_loopErased_subpath {V : Type*} [DecidableEq V]
    {r : V → V → Prop} (hsym : ∀ a b, r a b → r b a)
    (hirr : ∀ a, ¬ r a a) {γ : List V} (hne : γ ≠ [])
    (hchain : γ.IsChain r) :
    ∃ η : List V, ∃ hη : η ≠ [],
      η.Sublist γ ∧
      (∀ {u v : V}, Consecutive η u v → Consecutive γ u v) ∧
      η.head hη = γ.head hne ∧ η.getLast hη = γ.getLast hne ∧
      η.Nodup ∧ η.IsChain r := by
  let G : SimpleGraph V :=
    { Adj := r, symm := ⟨hsym⟩, loopless := ⟨hirr⟩ }
  let w : G.Walk (γ.head hne) (γ.getLast hne) :=
    SimpleGraph.Walk.ofSupport γ hne hchain
  let p := w.toPath
  let q : G.Walk (γ.head hne) (γ.getLast hne) := p
  let η := q.support
  have hη : η ≠ [] := q.support_ne_nil
  have hwSupport : w.support = γ := by
    exact SimpleGraph.Walk.support_ofSupport hne hchain
  have hsub : η.Sublist γ := by
    change w.bypass.support.Sublist γ
    simpa only [hwSupport] using w.support_bypass_sublist_support
  refine ⟨η, hη, hsub, ?_, ?_, ?_, p.nodup_support, ?_⟩
  · intro u v huv
    have hrel : G.Adj u v := Consecutive.rel q.isChain_adj_support huv
    let d : G.Dart := ⟨⟨u, v⟩, hrel⟩
    have hdη : d ∈ q.darts :=
      (q.mem_darts_iff_infix_support hrel).mpr
        (isInfix_pair_iff_consecutive.mpr huv)
    have hdw : d ∈ w.darts := w.darts_toPath_subset_darts hdη
    have hi := (w.mem_darts_iff_infix_support hrel).mp hdw
    exact isInfix_pair_iff_consecutive.mp (hwSupport ▸ hi)
  · exact q.head_support
  · exact q.getLast_support
  · exact q.isChain_adj_support

/-- A suffix beginning at the last visit to a specified starting arc. -/
theorem exists_lastContact_suffix {V : Type*} (A : Set V) {γ : List V}
    (hA : ∃ z ∈ γ, z ∈ A) :
    ∃ σ : List V, σ.IsSuffix γ ∧ ∃ hσ : σ ≠ [],
      σ.head hσ ∈ A ∧ ∀ z ∈ σ.tail, z ∉ A := by
  induction γ with
  | nil => simp at hA
  | cons a tail ih =>
      by_cases ht : ∃ z ∈ tail, z ∈ A
      · obtain ⟨σ, hσsuffix, hσ, hhead, htail⟩ := ih ht
        exact ⟨σ, hσsuffix.trans (List.suffix_cons a tail), hσ, hhead, htail⟩
      · have ha : a ∈ A := by
          obtain ⟨z, hz, hzA⟩ := hA
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hzA
          · exact False.elim (ht ⟨z, hz, hzA⟩)
        refine ⟨a :: tail, List.suffix_refl _, List.cons_ne_nil _ _, ha, ?_⟩
        intro z hz hzA
        exact ht ⟨z, hz, hzA⟩

/-- A prefix ending at the first visit to a specified target arc. -/
theorem exists_firstContact_prefix {V : Type*} (B : Set V) {γ : List V}
    (hB : ∃ z ∈ γ, z ∈ B) :
    ∃ τ : List V, τ.IsPrefix γ ∧ ∃ hτ : τ ≠ [],
      τ.getLast hτ ∈ B ∧ ∀ z ∈ τ.dropLast, z ∉ B := by
  induction γ with
  | nil => simp at hB
  | cons a tail ih =>
      by_cases ha : a ∈ B
      · refine ⟨[a], ⟨tail, rfl⟩, List.cons_ne_nil _ [], by simpa using ha, ?_⟩
        simp
      · have ht : ∃ z ∈ tail, z ∈ B := by
          obtain ⟨z, hz, hzB⟩ := hB
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact False.elim (ha hzB)
          · exact ⟨z, hz, hzB⟩
        obtain ⟨τ, hτprefix, hτ, hlast, hdrop⟩ := ih ht
        obtain ⟨rest, hrest⟩ := hτprefix
        refine ⟨a :: τ, ⟨rest, by simpa using congrArg (a :: ·) hrest⟩,
          List.cons_ne_nil _ _, ?_, ?_⟩
        · rw [List.getLast_cons hτ]
          exact hlast
        · rw [List.dropLast_cons_of_ne_nil hτ]
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact hdrop z hz

/-- A crossing with vertex-simple support and exactly one terminal contact
with each endpoint arc: the tail avoids the start arc and `dropLast` avoids
the target arc. -/
def IsNormalizedCrossingPath {V : Type*} (D A B : Set V)
    (r : V → V → Prop) (P : V → Prop) (γ : List V) : Prop :=
  IsCrossingPath D A B r P γ ∧ γ.Nodup ∧
    (∀ z ∈ γ.tail, z ∉ A) ∧ (∀ z ∈ γ.dropLast, z ∉ B)

/-- **Source-quad path normalization.**  An arbitrary self-touching or
backtracking crossing has a normalized sublist witness.  Every reduced edge
occurs in the original list, not merely between vertices of the original. -/
theorem exists_normalizedCrossingPath_of_isCrossingPath {V : Type*}
    [DecidableEq V] {r : V → V → Prop}
    (hsym : ∀ a b, r a b → r b a) (hirr : ∀ a, ¬ r a a)
    {D A B : Set V} {P : V → Prop} {γ : List V}
    (hγ : IsCrossingPath D A B r P γ) :
    ∃ η : List V, η.Sublist γ ∧
      (∀ {u v : V}, Consecutive η u v → Consecutive γ u v) ∧
      IsNormalizedCrossingPath D A B r P η := by
  classical
  obtain ⟨hne, hhead, hlast, hmem, hchain⟩ := hγ
  obtain ⟨η, hη, hsub, hedges, hηhead, hηlast, hηnodup, hηchain⟩ :=
    exists_loopErased_subpath hsym hirr hne hchain
  have hstart : η.head hη ∈ A := hηhead ▸ hhead
  have hηstart : ∃ z ∈ η, z ∈ A := ⟨η.head hη, List.head_mem hη, hstart⟩
  obtain ⟨σ, hσsuffix, hσ, hσhead, hσtail⟩ :=
    exists_lastContact_suffix A hηstart
  have hσlast : σ.getLast hσ = η.getLast hη := by
    obtain ⟨pre, hpre⟩ := hσsuffix
    subst η
    exact (List.getLast_append_of_ne_nil _ hσ).symm
  have htarget : σ.getLast hσ ∈ B := by
    rw [hσlast, hηlast]
    exact hlast
  have hσtarget : ∃ z ∈ σ, z ∈ B := ⟨σ.getLast hσ, List.getLast_mem hσ, htarget⟩
  obtain ⟨τ, hτprefix, hτ, hτlast, hτdrop⟩ :=
    exists_firstContact_prefix B hσtarget
  have hτsubσ : τ.Sublist σ := hτprefix.sublist
  have hσsubη : σ.Sublist η := hσsuffix.sublist
  have hτnodup : τ.Nodup := (hτsubσ.trans hσsubη).nodup hηnodup
  have hτchain : τ.IsChain r := (hηchain.suffix hσsuffix).prefix hτprefix
  have hτhead : τ.head hτ ∈ A := by
    obtain ⟨rest, hrest⟩ := hτprefix
    have heq : τ.head hτ = σ.head hσ := by
      subst σ
      exact (List.head_append_of_ne_nil hτ).symm
    rw [heq]
    exact hσhead
  have hτtail : ∀ z ∈ τ.tail, z ∉ A := by
    obtain ⟨rest, hrest⟩ := hτprefix
    intro z hz
    apply hσtail z
    rw [← hrest, List.tail_append_of_ne_nil hτ]
    exact List.mem_append_left rest hz
  have hτmem : ∀ z ∈ τ, z ∈ D ∧ P z := by
    intro z hz
    apply hmem z
    exact hsub.subset (hσsuffix.mem (hτprefix.mem hz))
  refine ⟨τ, (hτsubσ.trans hσsubη).trans hsub, ?_, ?_⟩
  · intro u v huv
    apply hedges
    exact isInfix_pair_iff_consecutive.mp
      ((isInfix_pair_iff_consecutive.mpr huv).trans
        (hτprefix.isInfix.trans hσsuffix.isInfix))
  · exact ⟨⟨hτ, hτhead, hτlast, hτmem, hτchain⟩, hτnodup, hτtail, hτdrop⟩

/-- Trace form of the preceding source-quad normalization, for paths on the
actual square lattice. -/
theorem exists_normalizedCrossingPath_pathTrace_subset {r : Vertex → Vertex → Prop}
    (hsym : ∀ a b, r a b → r b a) (hirr : ∀ a, ¬ r a a)
    {D A B : Set Vertex} {P : Vertex → Prop} {γ : List Vertex}
    (hγ : IsCrossingPath D A B r P γ) :
    ∃ η : List Vertex, η.Sublist γ ∧ PathTrace η ⊆ PathTrace γ ∧
      IsNormalizedCrossingPath D A B r P η := by
  obtain ⟨η, hsub, hedges, hnorm⟩ :=
    exists_normalizedCrossingPath_of_isCrossingPath hsym hirr hγ
  exact ⟨η, hsub, pathTrace_subset_of_consecutive_imp hedges, hnorm⟩

/-- Reversing a normalized path interchanges its two endpoint-arc contact
conditions and preserves its geometric trace. -/
theorem isNormalizedCrossingPath_reverse {V : Type*} {r : V → V → Prop}
    (hsym : ∀ a b, r a b → r b a) {D A B : Set V} {P : V → Prop} {γ : List V}
    (h : IsNormalizedCrossingPath D A B r P γ) :
    IsNormalizedCrossingPath D B A r P γ.reverse := by
  obtain ⟨⟨hne, hhead, hlast, hmem, hchain⟩, hnodup, htail, hdrop⟩ := h
  have hrne : γ.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  refine ⟨⟨hrne, ?_, ?_, ?_, ?_⟩, List.nodup_reverse.mpr hnodup, ?_, ?_⟩
  · rw [List.head_reverse]
    exact hlast
  · rw [List.getLast_reverse]
    exact hhead
  · intro z hz
    rw [List.mem_reverse] at hz
    exact hmem z hz
  · rw [List.isChain_reverse]
    exact hchain.imp (fun _ _ huv => hsym _ _ huv)
  · intro z hz
    rw [List.tail_reverse, List.mem_reverse] at hz
    exact hdrop z hz
  · intro z hz
    rw [List.dropLast_reverse, List.mem_reverse] at hz
    exact htail z hz

/-- Existence of a crossing is equivalent to existence of its normalized
single-contact, loop-free witnesses. -/
theorem crossing_iff_exists_normalizedCrossingPath {V : Type*} [DecidableEq V]
    {r : V → V → Prop} (hsym : ∀ a b, r a b → r b a)
    (hirr : ∀ a, ¬ r a a) (D A B : Set V) (P : V → Prop) :
    Crossing D A B r P ↔ ∃ γ, IsNormalizedCrossingPath D A B r P γ := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨η, _, _, hnorm⟩ :=
      exists_normalizedCrossingPath_of_isCrossingPath hsym hirr hγ
    exact ⟨η, hnorm⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, hγ.1⟩

/-- Exact normalized form of the root API's height crossing `CrossingIn`. -/
theorem crossingIn_iff_exists_normalizedCrossingPath {V : Type*} [DecidableEq V]
    {r : V → V → Prop} (hsym : ∀ a b, r a b → r b a)
    (hirr : ∀ a, ¬ r a a) (D A B : Set V) (h : V → ℤ) (I : Set ℤ) :
    CrossingIn D A B r h I ↔
      ∃ γ, IsNormalizedCrossingPath D A B r (fun z => h z ∈ I) γ := by
  exact crossing_iff_exists_normalizedCrossingPath hsym hirr D A B _

/-- Symmetry of ordinary source adjacency, in the form used by path
normalization. -/
theorem ordinaryAdjacent_symm' {v w : Vertex} (h : OrdinaryAdjacent v w) :
    OrdinaryAdjacent w v := by
  rw [ordinaryAdjacent_iff_coords] at h ⊢
  omega

/-- Ordinary source steps are loopless. -/
theorem ordinaryAdjacent_irrefl' (v : Vertex) : ¬ OrdinaryAdjacent v v := by
  rw [ordinaryAdjacent_iff_coords]
  omega

/-- Symmetry of diagonal source adjacency. -/
theorem crossAdjacent_symm' {v w : Vertex} (h : CrossAdjacent v w) :
    CrossAdjacent w v := by
  rw [crossAdjacent_iff_coords] at h ⊢
  omega

/-- Diagonal source steps are loopless. -/
theorem crossAdjacent_irrefl' (v : Vertex) : ¬ CrossAdjacent v v := by
  rw [crossAdjacent_iff_coords]
  omega

/-- Symmetry of source star adjacency, including axial two-steps. -/
theorem starAdjacent_symm' {v w : Vertex} (h : StarAdjacent v w) :
    StarAdjacent w v := by
  unfold StarAdjacent at h ⊢
  have hx : w.1 - v.1 = -(v.1 - w.1) := by omega
  have hy : w.2 - v.2 = -(v.2 - w.2) := by omega
  rw [hx, hy, abs_neg, abs_neg]
  exact h

/-- Source star steps are loopless. -/
theorem starAdjacent_irrefl' (v : Vertex) : ¬ StarAdjacent v v := by
  simp [StarAdjacent]

/-- **Correct level-two horizontal event, exactly in normalized form.**  This
is an equality of crossing events, not the missing planar duality assertion. -/
theorem horizontalGe_two_eq_normalized {V : Type*} [Fintype V]
    [DecidableEq V] {M : FiniteHomModel V} (Q : Quad V)
    (hsym : ∀ a b, Q.horizontalRel a b → Q.horizontalRel b a)
    (hirr : ∀ a, ¬ Q.horizontalRel a a) :
    horizontalGe (M := M) Q 2 =
      {h | ∃ γ, IsNormalizedCrossingPath Q.D Q.ab Q.cd Q.horizontalRel
        (fun z => 2 ≤ h.1 z) γ} := by
  ext h
  exact crossingIn_iff_exists_normalizedCrossingPath hsym hirr
    Q.D Q.ab Q.cd h.1 {t : ℤ | 2 ≤ t}

/-- **Correct level-two vertical event, exactly in normalized form.**  The
vertical relation is allowed to be source star adjacency; no ordinary-path
substitution is made. -/
theorem verticalLe_one_eq_normalized {V : Type*} [Fintype V]
    [DecidableEq V] {M : FiniteHomModel V} (Q : Quad V)
    (hsym : ∀ a b, Q.verticalRel a b → Q.verticalRel b a)
    (hirr : ∀ a, ¬ Q.verticalRel a a) :
    verticalLe (M := M) Q 1 =
      {h | ∃ γ, IsNormalizedCrossingPath Q.D Q.bc Q.da Q.verticalRel
        (fun z => h.1 z ≤ 1) γ} := by
  ext h
  exact crossingIn_iff_exists_normalizedCrossingPath hsym hirr
    Q.D Q.bc Q.da h.1 {t : ℤ | t ≤ 1}

end SquareIce.RaySpinka.PlanarDuality
