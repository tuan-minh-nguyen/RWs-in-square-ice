/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting connected separators

Using the boundary counting argument of Burton and Keane (1989), we count
pairwise disjoint connected vertex sets whose removal separates three
boundary vertices in a connected component. We choose a boundary vertex in
each relevant component and order the separated subsets by inclusion.

R. M. Burton and M. Keane, *Density and uniqueness in percolation*,
*Communications in Mathematical Physics* 121 (1989), 501–505.
[Paper](https://sites.math.northwestern.edu/~auffing/papers/BurtonKeane.pdf)
-/

namespace SquareIce.Components

/-- A family of distinct subsets of a nonempty finite set has fewer members
than the ground set if every member has at least two elements and intersecting
members are nested. -/
private theorem card_finsets_lt_of_pairwise_nested_or_disjoint
    {V : Type*} [DecidableEq V] (boundary : Finset V) (family : Finset (Finset V))
    (hboundary : boundary.Nonempty)
    (hsubset : ∀ S ∈ family, S ⊆ boundary)
    (hcard : ∀ S ∈ family, 2 ≤ S.card)
    (hnested : ∀ S ∈ family, ∀ T ∈ family, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    family.card < boundary.card := by
  induction boundary using Finset.strongInductionOn generalizing family with
  | _ boundary ih =>
    by_cases hfamily : family.Nonempty
    · obtain ⟨S, hS, hmin⟩ := family.exists_min_image Finset.card hfamily
      obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (hcard S hS)
      have haboundary := hsubset S hS ha
      have hbboundary := hsubset S hS hb
      have hcontains {T : Finset V} (hT : T ∈ family.erase S) {v : V}
          (hvS : v ∈ S) (hvT : v ∈ T) : S ⊂ T := by
        obtain ⟨hne, hT'⟩ := Finset.mem_erase.mp hT
        rcases hnested S hS T hT' with hST | hTS | hdisjoint
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨hST, Ne.symm hne⟩
        · exact (hne (Finset.eq_of_subset_of_card_le hTS (hmin T hT'))).elim
        · exact (Finset.disjoint_left.mp hdisjoint hvS hvT).elim
      let smaller := (family.erase S).image (fun T => T.erase a)
      have hinjective : Set.InjOn (fun T : Finset V => T.erase a) (family.erase S) := by
        intro T hT U hU hTU
        change T.erase a = U.erase a at hTU
        ext v
        have hmem {w : V} (hw : w ≠ a) : w ∈ T ↔ w ∈ U := by
          constructor
          · intro hwT
            have hm : w ∈ T.erase a := Finset.mem_erase.mpr ⟨hw, hwT⟩
            rw [hTU] at hm
            exact Finset.mem_of_mem_erase hm
          · intro hwU
            have hm : w ∈ U.erase a := Finset.mem_erase.mpr ⟨hw, hwU⟩
            rw [← hTU] at hm
            exact Finset.mem_of_mem_erase hm
        by_cases hv : v = a
        · subst v
          exact ⟨fun h => (hcontains hU hb ((hmem hab.symm).mp
            ((hcontains hT ha h).subset hb))).subset ha,
            fun h => (hcontains hT hb ((hmem hab.symm).mpr
              ((hcontains hU ha h).subset hb))).subset ha⟩
        · exact hmem hv
      have hsmallerSubset : ∀ T ∈ smaller, T ⊆ boundary.erase a := by
        intro T hT
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
        intro v hv
        obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_erase.mpr ⟨hne, hsubset U (Finset.mem_of_mem_erase hU) hv⟩
      have hsmallerCard : ∀ T ∈ smaller, 2 ≤ T.card := by
        intro T hT
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
        by_cases haU : a ∈ U
        · have hlt := Finset.card_lt_card (hcontains hU ha haU)
          have hSCard := hcard S hS
          rw [Finset.card_erase_of_mem haU]
          omega
        · simpa only [Finset.erase_eq_of_notMem haU] using
            hcard U (Finset.mem_of_mem_erase hU)
      have hsmallerNested : ∀ T ∈ smaller, ∀ U ∈ smaller,
          T ⊆ U ∨ U ⊆ T ∨ Disjoint T U := by
        intro T hT U hU
        obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨U', hU', rfl⟩ := Finset.mem_image.mp hU
        rcases hnested T' (Finset.mem_of_mem_erase hT') U' (Finset.mem_of_mem_erase hU')
          with hTU | hUT | hdisjoint
        · exact Or.inl (Finset.erase_subset_erase a hTU)
        · exact Or.inr (Or.inl (Finset.erase_subset_erase a hUT))
        · exact Or.inr (Or.inr
            (hdisjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
      have hlt := ih (boundary.erase a) (Finset.erase_ssubset haboundary) smaller
        ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbboundary⟩⟩
        hsmallerSubset hsmallerCard hsmallerNested
      change ((family.erase S).image (fun T => T.erase a)).card < (boundary.erase a).card at hlt
      rw [Finset.card_image_of_injOn hinjective, Finset.card_erase_of_mem hS,
        Finset.card_erase_of_mem haboundary] at hlt
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hfamily, Finset.card_empty]
      exact Finset.card_pos.mpr hboundary

/-- Delete every edge incident to the indicated vertices. The vertex type
is retained, with every deleted vertex isolated. -/
def deleteVertices {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ S ∧ w ∉ S
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl v h := G.loopless.irrefl v h.1

section Graph

variable {V : Type*} {G : SimpleGraph V} {S T : Set V} {u v r : V}

theorem deleteVertices_le : deleteVertices G S ≤ G := fun _ _ h => h.1

theorem deleteVertices_anti (h : S ⊆ T) :
    deleteVertices G T ≤ deleteVertices G S :=
  fun _ _ hadj => ⟨hadj.1, fun hv => hadj.2.1 (h hv), fun hv => hadj.2.2 (h hv)⟩

theorem notMem_of_reachable_deleteVertices (hu : u ∉ S)
    (h : (deleteVertices G S).Reachable u v) : v ∉ S := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hadj _ => exact hadj.2.2

theorem exists_adj_mem_of_not_reachable_deleteVertices
    (h : G.Reachable u v) (hu : u ∉ S) (hn : ¬ (deleteVertices G S).Reachable u v) :
    ∃ a b, (deleteVertices G S).Reachable u a ∧ G.Adj a b ∧ b ∈ S := by
  obtain ⟨p⟩ := h
  obtain ⟨d, _, hleft, hright⟩ :=
    p.exists_boundary_dart {a | (deleteVertices G S).Reachable u a}
      SimpleGraph.Reachable.rfl hn
  refine ⟨d.fst, d.snd, hleft, d.adj, ?_⟩
  by_contra hd
  exact hright (hleft.trans (SimpleGraph.Adj.reachable
    (G := deleteVertices G S) ⟨d.adj, notMem_of_reachable_deleteVertices hu hleft, hd⟩))

private theorem reachable_deleteVertices_of_induce
    (hS : (G.induce S).Preconnected) (hST : Disjoint S T) (hu : u ∈ S) (hv : v ∈ S) :
    (deleteVertices G T).Reachable u v := by
  let inclusion : G.induce S →g deleteVertices G T :=
    ⟨Subtype.val, fun {a b} h =>
      ⟨h, fun ha => Set.disjoint_left.mp hST a.property ha,
        fun hb => Set.disjoint_left.mp hST b.property hb⟩⟩
  exact (hS ⟨u, hu⟩ ⟨v, hv⟩).map inclusion

private theorem reachable_deleteVertices_of_forall_reachable
    (h : (deleteVertices G S).Reachable u v)
    (havoid : ∀ w, (deleteVertices G S).Reachable u w → w ∉ T) :
    (deleteVertices G T).Reachable u v := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail hpre hadj ih =>
    rename_i a b
    have ha : (deleteVertices G S).Reachable u a :=
      SimpleGraph.reachable_eq_reflTransGen.symm ▸ hpre
    exact ih.trans (SimpleGraph.Adj.reachable (G := deleteVertices G T)
      ⟨hadj.1, havoid a ha, havoid b (ha.trans hadj.reachable)⟩)

private theorem reachable_separator_of_connected_induce
    (hS : (G.induce S).Preconnected) (hST : Disjoint S T)
    (h : ∃ a ∈ S, (deleteVertices G T).Reachable r a) :
    ∀ a ∈ S, (deleteVertices G T).Reachable r a := by
  obtain ⟨a, ha, hra⟩ := h
  exact fun b hb => hra.trans (reachable_deleteVertices_of_induce hS hST ha hb)

private theorem reachable_separator_or_reachable_separator
    (hru : G.Reachable r u) (hu : u ∈ S) (hrS : r ∉ S) (hrT : r ∉ T)
    (hST : Disjoint S T) :
    (∃ a ∈ S, (deleteVertices G T).Reachable r a) ∨
      (∃ a ∈ T, (deleteVertices G S).Reachable r a) := by
  have hr : r ∉ S ∪ T := fun h => h.elim hrS hrT
  have hn : ¬ (deleteVertices G (S ∪ T)).Reachable r u :=
    fun h => notMem_of_reachable_deleteVertices hr h (Or.inl hu)
  obtain ⟨a, b, hra, hab, hb⟩ := exists_adj_mem_of_not_reachable_deleteVertices hru hr hn
  have ha := notMem_of_reachable_deleteVertices hr hra
  rcases hb with hbS | hbT
  · have hra' := hra.mono (deleteVertices_anti (Set.subset_union_right (s := S) (t := T)))
    exact Or.inl ⟨b, hbS, hra'.trans (SimpleGraph.Adj.reachable (G := deleteVertices G T)
      ⟨hab, fun haT => ha (Or.inr haT), Set.disjoint_left.mp hST hbS⟩)⟩
  · have hra' := hra.mono (deleteVertices_anti (Set.subset_union_left (s := S) (t := T)))
    exact Or.inr ⟨b, hbT, hra'.trans (SimpleGraph.Adj.reachable (G := deleteVertices G S)
      ⟨hab, fun haS => ha (Or.inl haS), fun hbS => Set.disjoint_left.mp hST hbS hbT⟩)⟩

private theorem reachable_separator_of_not_reachable_root
    (hST : Disjoint S T) (hroot : ∀ a ∈ S, (deleteVertices G T).Reachable r a)
    (hru : G.Reachable r u) (huT : u ∉ T) (hnu : ¬ (deleteVertices G T).Reachable r u) :
    ∃ b ∈ T, (deleteVertices G S).Reachable u b := by
  obtain ⟨a, b, hua, hab, hb⟩ :=
    exists_adj_mem_of_not_reachable_deleteVertices hru.symm huT (fun h => hnu h.symm)
  have havoid (w : V) (huw : (deleteVertices G T).Reachable u w) : w ∉ S :=
    fun hw => hnu ((hroot w hw).trans huw.symm)
  exact ⟨b, hb, (reachable_deleteVertices_of_forall_reachable hua havoid).trans
    (SimpleGraph.Adj.reachable (G := deleteVertices G S)
      ⟨hab, havoid a hua, fun hbS => Set.disjoint_left.mp hST hbS hb⟩)⟩

end Graph

/-- A connected vertex set disjoint from the boundary whose removal
separates three boundary vertices in its original connected component. -/
structure ThreeBranchSeparator {V : Type*} (G : SimpleGraph V) (boundary : Finset V) where
  vertices : Set V
  preconnected : (G.induce vertices).Preconnected
  disjoint_boundary : Disjoint vertices (boundary : Set V)
  center : V
  center_mem : center ∈ vertices
  terminal : Fin 3 → V
  terminal_mem (i : Fin 3) : terminal i ∈ boundary
  reachable_terminal (i : Fin 3) : G.Reachable center (terminal i)
  not_reachable {i j : Fin 3} (hij : i ≠ j) :
    ¬ (deleteVertices G vertices).Reachable (terminal i) (terminal j)

namespace ThreeBranchSeparator

variable {V : Type*} {G : SimpleGraph V} {boundary : Finset V}

private noncomputable def componentBoundary (A : ThreeBranchSeparator G boundary) :
    Finset V := by
  classical
  exact boundary.filter (G.Reachable A.center)

private theorem mem_componentBoundary (A : ThreeBranchSeparator G boundary) {b : V} :
    b ∈ A.componentBoundary ↔ b ∈ boundary ∧ G.Reachable A.center b := by
  classical
  exact Finset.mem_filter

private theorem componentBoundary_nonempty (A : ThreeBranchSeparator G boundary) :
    A.componentBoundary.Nonempty :=
  ⟨A.terminal 0, A.mem_componentBoundary.mpr ⟨A.terminal_mem 0, A.reachable_terminal 0⟩⟩

private noncomputable def root (A : ThreeBranchSeparator G boundary) : V :=
  A.componentBoundary_nonempty.choose

private theorem root_spec (A : ThreeBranchSeparator G boundary) :
    A.root ∈ boundary ∧ G.Reachable A.center A.root :=
  A.mem_componentBoundary.mp A.componentBoundary_nonempty.choose_spec

private theorem root_eq (A C : ThreeBranchSeparator G boundary)
    (hAC : G.Reachable A.center C.center) : A.root = C.root := by
  have heq : A.componentBoundary = C.componentBoundary := by
    ext b
    simp only [mem_componentBoundary]
    exact and_congr_right' ⟨hAC.symm.trans, hAC.trans⟩
  have hchoose {S T : Finset V} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
      hS.choose = hT.choose := by
    subst T
    rfl
  exact hchoose heq A.componentBoundary_nonempty C.componentBoundary_nonempty

private theorem notMem_of_mem_boundary (A : ThreeBranchSeparator G boundary)
    {b : V} (hb : b ∈ boundary) : b ∉ A.vertices :=
  fun hbA => Set.disjoint_left.mp A.disjoint_boundary hbA hb

private noncomputable def separatedBoundary (A : ThreeBranchSeparator G boundary) (r : V) :
    Finset V := by
  classical
  exact boundary.filter fun b =>
    G.Reachable r b ∧ ¬ (deleteVertices G A.vertices).Reachable r b

private theorem mem_separatedBoundary (A : ThreeBranchSeparator G boundary) {r b : V} :
    b ∈ A.separatedBoundary r ↔
      b ∈ boundary ∧ G.Reachable r b ∧ ¬ (deleteVertices G A.vertices).Reachable r b := by
  classical
  exact Finset.mem_filter

private theorem exists_not_reachable_in_separatedBoundary (A : ThreeBranchSeparator G boundary)
    {r : V} (hr : G.Reachable A.center r) :
    ∃ b ∈ A.separatedBoundary r, ∃ c ∈ A.separatedBoundary r,
      ¬ (deleteVertices G A.vertices).Reachable b c := by
  let H := deleteVertices G A.vertices
  have hmember (i : Fin 3) (hi : ¬ H.Reachable r (A.terminal i)) :
      A.terminal i ∈ A.separatedBoundary r :=
    A.mem_separatedBoundary.mpr ⟨A.terminal_mem i, hr.symm.trans (A.reachable_terminal i), hi⟩
  by_cases h₀ : H.Reachable r (A.terminal 0)
  · refine ⟨A.terminal 1, hmember 1 ?_, A.terminal 2, hmember 2 ?_,
      A.not_reachable (by decide : (1 : Fin 3) ≠ 2)⟩
    · exact fun h₁ => A.not_reachable (by decide : (0 : Fin 3) ≠ 1) (h₀.symm.trans h₁)
    · exact fun h₂ => A.not_reachable (by decide : (0 : Fin 3) ≠ 2) (h₀.symm.trans h₂)
  · by_cases h₁ : H.Reachable r (A.terminal 1)
    · refine ⟨A.terminal 0, hmember 0 h₀, A.terminal 2, hmember 2 ?_,
        A.not_reachable (by decide : (0 : Fin 3) ≠ 2)⟩
      exact fun h₂ => A.not_reachable (by decide : (1 : Fin 3) ≠ 2) (h₁.symm.trans h₂)
    · exact ⟨A.terminal 0, hmember 0 h₀, A.terminal 1, hmember 1 h₁,
        A.not_reachable (by decide : (0 : Fin 3) ≠ 1)⟩

private theorem two_le_card_separatedBoundary (A : ThreeBranchSeparator G boundary)
    {r : V} (hr : G.Reachable A.center r) : 2 ≤ (A.separatedBoundary r).card := by
  obtain ⟨b, hb, c, hc, hbc⟩ := A.exists_not_reachable_in_separatedBoundary hr
  exact Finset.one_lt_card_iff.mpr
    ⟨b, c, hb, hc, fun e => hbc (e ▸ SimpleGraph.Reachable.rfl)⟩

private theorem ssubset_or_disjoint_of_reachable_separator (A C : ThreeBranchSeparator G boundary)
    {r : V} (hr : G.Reachable A.center r) (hAC : Disjoint A.vertices C.vertices)
    (hA : ∃ a ∈ A.vertices, (deleteVertices G C.vertices).Reachable r a) :
    C.separatedBoundary r ⊂ A.separatedBoundary r ∨
      Disjoint (A.separatedBoundary r) (C.separatedBoundary r) := by
  classical
  let H := deleteVertices G A.vertices
  have h_attach {b : V} (hb : b ∈ C.separatedBoundary r) :
      ∃ c ∈ C.vertices, H.Reachable b c := by
    obtain ⟨hb, hrb, hn⟩ := C.mem_separatedBoundary.mp hb
    exact reachable_separator_of_not_reachable_root hAC
      (reachable_separator_of_connected_induce A.preconnected hAC hA)
      hrb (C.notMem_of_mem_boundary hb) hn
  by_cases hC : ∃ c ∈ C.vertices, H.Reachable r c
  · right
    refine Finset.disjoint_left.mpr fun b hbA hbC => ?_
    obtain ⟨c, hc, hbc⟩ := h_attach hbC
    exact (A.mem_separatedBoundary.mp hbA).2.2
      ((reachable_separator_of_connected_induce C.preconnected hAC.symm hC c hc).trans hbc.symm)
  · left
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro b hb
      obtain ⟨c, hc, hbc⟩ := h_attach hb
      obtain ⟨hb', hrb, _⟩ := C.mem_separatedBoundary.mp hb
      exact A.mem_separatedBoundary.mpr ⟨hb', hrb, fun h => hC ⟨c, hc, h.trans hbc⟩⟩
    · intro heq
      obtain ⟨b, hb, c, hc, hbc⟩ := A.exists_not_reachable_in_separatedBoundary hr
      rw [← heq] at hb hc
      obtain ⟨b', hb', hbb'⟩ := h_attach hb
      obtain ⟨c', hc', hcc'⟩ := h_attach hc
      exact hbc (hbb'.trans ((reachable_deleteVertices_of_induce C.preconnected
        hAC.symm hb' hc').trans hcc'.symm))

private theorem ssubset_or_ssubset_or_disjoint (A C : ThreeBranchSeparator G boundary)
    (hAC : Disjoint A.vertices C.vertices) :
    A.separatedBoundary A.root ⊂ C.separatedBoundary C.root ∨
      C.separatedBoundary C.root ⊂ A.separatedBoundary A.root ∨
      Disjoint (A.separatedBoundary A.root) (C.separatedBoundary C.root) := by
  classical
  by_cases hcenters : G.Reachable A.center C.center
  · rw [← A.root_eq C hcenters]
    have hA := A.root_spec
    have hrC := hcenters.symm.trans hA.2
    rcases reachable_separator_or_reachable_separator hA.2.symm A.center_mem
      (A.notMem_of_mem_boundary hA.1) (C.notMem_of_mem_boundary hA.1) hAC with ha | hc
    · exact Or.inr (A.ssubset_or_disjoint_of_reachable_separator C hA.2 hAC ha)
    · rcases C.ssubset_or_disjoint_of_reachable_separator A hrC hAC.symm hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
  · right
    right
    refine Finset.disjoint_left.mpr fun b hbA hbC => hcenters ?_
    have hbRA := (A.mem_separatedBoundary.mp hbA).2.1
    have hbRC := (C.mem_separatedBoundary.mp hbC).2.1
    exact (A.root_spec.2.trans hbRA).trans (C.root_spec.2.trans hbRC).symm

/-- The number of pairwise disjoint connected sets whose deletion separates
three boundary vertices in the same connected component is strictly less
than the size of the nonempty boundary. -/
theorem card_lt_card_boundary {ι : Type*} (indices : Finset ι)
    (separators : ∀ i ∈ indices, ThreeBranchSeparator G boundary)
    (hboundary : boundary.Nonempty)
    (hdisjoint : ∀ i (hi : i ∈ indices) j (hj : j ∈ indices), i ≠ j →
      Disjoint (separators i hi).vertices (separators j hj).vertices) :
    indices.card < boundary.card := by
  classical
  let attachRoot (i : {i // i ∈ indices}) : Finset V :=
    (separators i.val i.property).separatedBoundary (separators i.val i.property).root
  let family := indices.attach.image attachRoot
  have hinj : Set.InjOn attachRoot indices.attach := by
    intro i _ j _ heq
    by_contra h
    have hij : i.val ≠ j.val := fun hv => h (Subtype.ext hv)
    rcases (separators i.val i.property).ssubset_or_ssubset_or_disjoint
      (separators j.val j.property) (hdisjoint i.val i.property j.val j.property hij) with
      hlt | hlt | hsep
    · exact (Finset.ssubset_iff_subset_ne.mp hlt).2 heq
    · exact (Finset.ssubset_iff_subset_ne.mp hlt).2 heq.symm
    · have hcard := (separators i.val i.property).two_le_card_separatedBoundary
        (separators i.val i.property).root_spec.2
      change 2 ≤ (attachRoot i).card at hcard
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (attachRoot i).card from by omega)
      have hb' : b ∈ attachRoot j := heq ▸ hb
      exact Finset.disjoint_left.mp hsep hb hb'
  have hcard : family.card = indices.card := by
    simp only [family, Finset.card_image_of_injOn hinj, Finset.card_attach]
  rw [← hcard]
  refine card_finsets_lt_of_pairwise_nested_or_disjoint boundary family hboundary ?_ ?_ ?_
  · intro S hS b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact ((separators i.val i.property).mem_separatedBoundary.mp hb).1
  · intro S hS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact (separators i.val i.property).two_le_card_separatedBoundary
      (separators i.val i.property).root_spec.2
  · intro S hS T hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
    by_cases hij : i.val = j.val
    · rw [Subtype.ext hij]
      exact Or.inl Finset.Subset.rfl
    · rcases (separators i.val i.property).ssubset_or_ssubset_or_disjoint
        (separators j.val j.property) (hdisjoint i.val i.property j.val j.property hij) with
        hlt | hlt | hsep
      · exact Or.inl hlt.subset
      · exact Or.inr (Or.inl hlt.subset)
      · exact Or.inr (Or.inr hsep)

end ThreeBranchSeparator

/-- The vertex set is connected, and deleting it leaves three distinct
infinite components of the original component that contains it. -/
structure ThreeInfiniteBranches {V : Type*} (G : SimpleGraph V) (vertices : Set V) where
  preconnected : (G.induce vertices).Preconnected
  center : V
  center_mem : center ∈ vertices
  branch : Fin 3 → V
  branch_notMem (i : Fin 3) : branch i ∉ vertices
  reachable_branch (i : Fin 3) : G.Reachable center (branch i)
  infinite (i : Fin 3) : {b | (deleteVertices G vertices).Reachable (branch i) b}.Infinite
  not_reachable {i j : Fin 3} (hij : i ≠ j) :
    ¬ (deleteVertices G vertices).Reachable (branch i) (branch j)

namespace ThreeInfiniteBranches

open Set

variable {V : Type*} {G : SimpleGraph V} {vertices : Set V}

private theorem exists_boundary_vertex (A : ThreeInfiniteBranches G vertices)
    (box boundary : Finset V) (hbox : vertices ⊆ (box : Set V))
    (hdisjoint : Disjoint vertices (boundary : Set V))
    (hboundary : ∀ {a b}, a ∈ box → b ∉ box → G.Adj a b → a ∈ boundary)
    (i : Fin 3) :
    ∃ b ∈ boundary,
      (deleteVertices G (box : Set V)ᶜ).Reachable A.center b ∧
      (deleteVertices G vertices).Reachable (A.branch i) b := by
  let H := deleteVertices G vertices
  let J := deleteVertices G (box : Set V)ᶜ
  have hn : ¬ H.Reachable (A.branch i) A.center :=
    fun h => notMem_of_reachable_deleteVertices (A.branch_notMem i) h A.center_mem
  obtain ⟨a, s, hra, has, hs⟩ := exists_adj_mem_of_not_reachable_deleteVertices
    (A.reachable_branch i).symm (A.branch_notMem i) hn
  have ha : a ∈ box := by
    by_contra h
    exact Set.disjoint_left.mp hdisjoint hs (hboundary (hbox hs) h has.symm)
  obtain ⟨z, hraz, hz⟩ := (A.infinite i).exists_notMem_finset box
  have hrz : H.Reachable (A.branch i) z := hraz
  have havoidz : ¬ (deleteVertices H (box : Set V)ᶜ).Reachable a z :=
    fun h => notMem_of_reachable_deleteVertices (by simpa using ha) h hz
  obtain ⟨b, c, hab, hbc, hc⟩ := exists_adj_mem_of_not_reachable_deleteVertices
    (hra.symm.trans hrz) (by simpa using ha) havoidz
  have hb : b ∈ box := by
    have h := notMem_of_reachable_deleteVertices (by simpa using ha) hab
    simpa using h
  have hJ : deleteVertices H (box : Set V)ᶜ ≤ J :=
    fun _ _ h => ⟨h.1.1, h.2.1, h.2.2⟩
  have hH : deleteVertices H (box : Set V)ᶜ ≤ H := deleteVertices_le
  have hvs : J.Reachable A.center s := reachable_deleteVertices_of_induce A.preconnected
    (Set.disjoint_left.mpr fun _ hv hvo => hvo (hbox hv)) A.center_mem hs
  have hsa : J.Adj s a :=
    ⟨has.symm, by simpa using hbox hs, by simpa using ha⟩
  exact ⟨b, hboundary hb hc hbc.1, (hvs.trans hsa.reachable).trans (hab.mono hJ),
    hra.trans (hab.mono hH)⟩

/-- A connected separator with three infinite branches that lies strictly
inside a finite vertex set separates three vertices on its boundary. -/
noncomputable def toThreeBranchSeparator (A : ThreeInfiniteBranches G vertices)
    (box boundary : Finset V) (hbox : vertices ⊆ (box : Set V))
    (hdisjoint : Disjoint vertices (boundary : Set V))
    (hboundary : ∀ {a b}, a ∈ box → b ∉ box → G.Adj a b → a ∈ boundary) :
    ThreeBranchSeparator (deleteVertices G (box : Set V)ᶜ) boundary := by
  let J := deleteVertices G (box : Set V)ᶜ
  have h (i : Fin 3) := A.exists_boundary_vertex box boundary hbox hdisjoint hboundary i
  let terminal (i : Fin 3) := (h i).choose
  have hTerminal (i : Fin 3) := (h i).choose_spec
  refine
    { vertices := vertices
      preconnected := ?_
      disjoint_boundary := hdisjoint
      center := A.center
      center_mem := A.center_mem
      terminal := terminal
      terminal_mem := fun i => (hTerminal i).1
      reachable_terminal := fun i => (hTerminal i).2.1
      not_reachable := ?_ }
  · intro u v
    let inclusion : G.induce vertices →g J.induce vertices :=
      ⟨id, fun {a b} hadj => ⟨hadj, by simpa using hbox a.property,
        by simpa using hbox b.property⟩⟩
    exact (A.preconnected u v).map inclusion
  · intro i j hij hreach
    have hle : deleteVertices J vertices ≤ deleteVertices G vertices :=
      fun _ _ h => ⟨h.1.1, h.2.1, h.2.2⟩
    exact A.not_reachable hij
      ((hTerminal i).2.2.trans ((hreach.mono hle).trans (hTerminal j).2.2.symm))

end ThreeInfiniteBranches

end SquareIce.Components
