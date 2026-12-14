import SquareIce.DCKMO.Geometry.CycleInterior

/-!
# Connectivity of the primal domain of a simple lattice cycle

The exposed sides of a finite set of cells have even incidence at every
vertex. A simple path contains no nonempty family of sides with even
incidence, and a simple cycle has no proper nonempty such family.
Applying these facts to a component of the primal interior proves
connectivity. We use the same parity identity to extract a crossing
from the exposed sides after removing a boundary arc.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight
open SimpleGraph
open scoped BigOperators

namespace SquareIce.DCKMOQuadParity

private theorem eq_empty_of_path_even {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {u v : X} (p : G.Walk u v) (hp : p.IsPath) (E : Finset (Sym2 X))
    (hE : E ⊆ p.edges.toFinset) (heven : ∀ f : X → ZMod 2, ∑ e ∈ E, endpointSum f e = 0) :
    E = ∅ := by
  induction p with
  | nil =>
    simpa only [Walk.edges_nil, List.toFinset_nil, Finset.subset_empty] using hE
  | @cons a b c hab q ih =>
    have hnot : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    by_cases hm : s(a, b) ∈ E
    · exfalso
      let f (x : X) : ZMod 2 := if x = a then 1 else 0
      have hsum : ∑ e ∈ E, endpointSum f e = endpointSum f s(a, b) := by
        apply Finset.sum_eq_single
        · intro e he hne
          have he' : e ∈ q.edges :=
            (List.mem_cons.mp (List.mem_toFinset.mp (hE he))).resolve_left hne
          induction e using Sym2.inductionOn with
          | hf x y =>
            have hx : x ≠ a := fun h => hnot (h ▸ q.fst_mem_support_of_mem_edges he')
            have hy : y ≠ a := fun h => hnot (h ▸ q.snd_mem_support_of_mem_edges he')
            simp [f, hx, hy]
        · exact fun h => (h hm).elim
      have hval : endpointSum f s(a, b) = 1 := by simp [f, hab.ne.symm]
      exact one_ne_zero ((hsum.trans hval).symm.trans (heven f))
    · apply ih (Walk.IsPath.mk' (List.nodup_cons.mp hp.support_nodup).2)
      intro e he
      have hen : e ≠ s(a, b) := fun h => hm (h ▸ he)
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hE he))).resolve_left hen)

/-- A family of edges of a simple cycle with even incidence is either
empty or contains all edges of the cycle. -/
theorem eq_empty_or_eq_cycle_edges_of_even {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {u : X} (p : G.Walk u u) (hp : p.IsCycle) (E : Finset (Sym2 X))
    (hE : E ⊆ p.edges.toFinset) (heven : ∀ f : X → ZMod 2, ∑ e ∈ E, endpointSum f e = 0) :
    E = ∅ ∨ E = p.edges.toFinset := by
  classical
  have hclosed (f : X → ZMod 2) : ∑ e ∈ p.edges.toFinset, endpointSum f e = 0 := by
    rw [sum_edges_toFinset p hp.isTrail, sum_endpointSum_walk, add_self_eq_zero]
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons hab q =>
    have hq : q.IsPath := ((Walk.cons_isCycle_iff q hab).mp hp).1
    let e₀ := (Walk.cons hab q).edges.head (by simp)
    by_cases hm : e₀ ∈ E
    · let F := (Walk.cons hab q).edges.toFinset \ E
      have hF (f : X → ZMod 2) : ∑ e ∈ F, endpointSum f e = 0 := by
        calc
          _ = (∑ e ∈ F, endpointSum f e) + (∑ e ∈ E, endpointSum f e) := by rw [heven f, add_zero]
          _ = _ := (Finset.sum_sdiff hE).trans (hclosed f)
      have hsub : F ⊆ q.edges.toFinset := by
        intro e he
        obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp he)).resolve_left
          (fun h => by have hh : e = e₀ := h; exact hn (hh.symm ▸ hm)))
      have hempty := eq_empty_of_path_even q hq F hsub hF
      exact Or.inr (Finset.Subset.antisymm hE (Finset.sdiff_eq_empty_iff_subset.mp hempty))
    · have hsub : E ⊆ q.edges.toFinset := by
        intro e he
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hE he))).resolve_left
          (fun h => by have hh : e = e₀ := h; exact hm (hh ▸ he)))
      exact Or.inl (eq_empty_of_path_even q hq E hsub heven)

end SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open SquareIce.DCKMOQuadParity

/-- The sum of vertex endpoint weights over the exposed sides of a
finite primal domain vanishes modulo two. -/
theorem sum_endpointSum_ambientGeneratedFaceBoundaryEdges
    (V : Set Lattice) [Fintype V] (f : Lattice → ZMod 2) :
    ∑ e ∈ ambientGeneratedFaceBoundaryEdges V, endpointSum f e = 0 := by
  classical
  let g (v : generatedFaceDomain V) := f v.1
  have hg (e : Sym2 (generatedFaceDomain V)) :
      endpointSum f (Sym2.map Subtype.val e) = endpointSum g e := by
    induction e using Sym2.inductionOn with
    | hf u v => rfl
  rw [ambientGeneratedFaceBoundaryEdges, Finset.sum_image
    (Sym2.map.injective Subtype.val_injective).injOn]
  simp only [hg]
  rw [← oddIncidenceEdges_generatedFaceCell V, ← sum_cells_eq_sum_oddIncidenceEdges]
  apply Finset.sum_eq_zero
  intro p _
  rw [sum_edges_toFinset _ (generatedFaceCell_isTrail V p),
    sum_endpointSum_walk, add_self_eq_zero]

/-- Equal cell sets have the same exposed sides. -/
theorem ambientGeneratedFaceBoundaryEdges_congr {V W : Set Lattice}
    [v : Fintype V] [w : Fintype W] (h : V = W) :
    ambientGeneratedFaceBoundaryEdges V = ambientGeneratedFaceBoundaryEdges W := by
  subst W
  cases Subsingleton.elim v w
  rfl

/-- Every lattice edge is a right or upper side of a primal cell. -/
theorem latticeEdge_eq_right_or_upper {e : Sym2 Lattice} (he : e ∈ latticeGraph.edgeSet) :
    (∃ p, e = rightDualSide p) ∨ ∃ p, e = upperDualSide p := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hhor (p : Lattice) : s(p, east p) = upperDualSide (east p) := by simp [upperDualSide, east]
    have hvert (p : Lattice) : s(p, north p) = rightDualSide (north p) := by simp [rightDualSide, north]
    have huv : ColoringAdjacent u v := he
    rcases huv with huv | huv | huv | huv
    · rw [huv]; exact Or.inr ⟨_, hhor u⟩
    · rw [← huv, Sym2.eq_swap]; exact Or.inr ⟨_, hhor v⟩
    · rw [huv]; exact Or.inl ⟨_, hvert u⟩
    · rw [← huv, Sym2.eq_swap]; exact Or.inl ⟨_, hvert v⟩

/-- A set with all its neighbours in a larger domain retained has
exposed sides only along the larger domain's boundary. -/
theorem ambientGeneratedFaceBoundaryEdges_subset_of_closedWithin
    {A V : Set Lattice} [Fintype A] [Fintype V] (hA : A ⊆ V)
    (hclosed : ∀ x ∈ A, ∀ y ∈ V, latticeGraph.Adj x y → y ∈ A) :
    ambientGeneratedFaceBoundaryEdges A ⊆ ambientGeneratedFaceBoundaryEdges V := by
  have hside {x y : Lattice} (hxy : latticeGraph.Adj x y)
      (he : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) :
      (x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V) := by
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hA hx, fun h => hy (hclosed _ hx _ h hxy)⟩
    · exact Or.inr ⟨fun h => hx (hclosed _ hy _ h hxy.symm), hA hy⟩
  intro e he
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet he) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [ambient_boundary_rightSide_iff] at he ⊢
    exact hside (show latticeGraph.Adj p (east p) from Or.inl rfl) he
  · simp only [ambient_boundary_upperSide_iff] at he ⊢
    exact hside (show latticeGraph.Adj p (north p) from Or.inr (Or.inr (Or.inl rfl))) he

/-- An exposed side of the union is an exposed side of at least one
of the two primal domains. -/
theorem ambientGeneratedFaceBoundaryEdges_union_subset {A B : Set Lattice}
    [Fintype A] [Fintype B] [Fintype (A ∪ B : Set Lattice)] :
    ambientGeneratedFaceBoundaryEdges (A ∪ B) ⊆
      ambientGeneratedFaceBoundaryEdges A ∪ ambientGeneratedFaceBoundaryEdges B := by
  intro e he
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet he) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [ambient_boundary_rightSide_iff, Set.mem_union, Finset.mem_union] at he ⊢
    tauto
  · simp only [ambient_boundary_upperSide_iff, Set.mem_union, Finset.mem_union] at he ⊢
    tauto

/-- Clipping a primal domain introduces exposed sides only along the
boundary of the clipping region. -/
theorem ambientGeneratedFaceBoundaryEdges_inter_subset {A B : Set Lattice}
    [Fintype A] [Fintype B] [Fintype (A ∩ B : Set Lattice)] :
    ambientGeneratedFaceBoundaryEdges (A ∩ B) ⊆
      ambientGeneratedFaceBoundaryEdges A ∪ ambientGeneratedFaceBoundaryEdges B := by
  intro e he
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet he) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [ambient_boundary_rightSide_iff, Set.mem_inter_iff, Finset.mem_union] at he ⊢
    tauto
  · simp only [ambient_boundary_upperSide_iff, Set.mem_inter_iff, Finset.mem_union] at he ⊢
    tauto

/-- A side exposed by a domain at the boundary of a larger set remains
exposed under any enlargement contained in the larger set. -/
theorem mem_ambientGeneratedFaceBoundaryEdges_of_outer {A B T : Set Lattice}
    [Fintype A] [Fintype B] [Fintype T] (hAB : A ⊆ B) (hBT : B ⊆ T)
    {e : Sym2 Lattice} (ha : e ∈ ambientGeneratedFaceBoundaryEdges A)
    (ht : e ∈ ambientGeneratedFaceBoundaryEdges T) : e ∈ ambientGeneratedFaceBoundaryEdges B := by
  have hside (x y : Lattice) (ha : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))
      (ht : (x ∈ T ∧ y ∉ T) ∨ (x ∉ T ∧ y ∈ T)) :
      (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B) := by
    have hx₁ : x ∈ A → x ∈ B := fun h => hAB h
    have hy₁ : y ∈ A → y ∈ B := fun h => hAB h
    have hx₂ : x ∈ B → x ∈ T := fun h => hBT h
    have hy₂ : y ∈ B → y ∈ T := fun h => hBT h
    tauto
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet ht) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [ambient_boundary_rightSide_iff] at ha ht ⊢
    exact hside _ _ ha ht
  · simp only [ambient_boundary_upperSide_iff] at ha ht ⊢
    exact hside _ _ ha ht

/-- Two primal subsets sharing an exposed side on their common outer
boundary have a common cell incident to that side. -/
theorem inter_nonempty_of_shared_outer_side {A B T : Set Lattice}
    [Fintype A] [Fintype B] [Fintype T] (hA : A ⊆ T) (hB : B ⊆ T)
    {e : Sym2 Lattice} (ha : e ∈ ambientGeneratedFaceBoundaryEdges A)
    (hb : e ∈ ambientGeneratedFaceBoundaryEdges B) (ht : e ∈ ambientGeneratedFaceBoundaryEdges T) :
    (A ∩ B).Nonempty := by
  have hside (x y : Lattice) (ha : (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))
      (hb : (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B))
      (ht : (x ∈ T ∧ y ∉ T) ∨ (x ∉ T ∧ y ∈ T)) : (A ∩ B).Nonempty := by
    have hx₁ : x ∈ A → x ∈ T := fun h => hA h
    have hy₁ : y ∈ A → y ∈ T := fun h => hA h
    have hx₂ : x ∈ B → x ∈ T := fun h => hB h
    have hy₂ : y ∈ B → y ∈ T := fun h => hB h
    have hm : (x ∈ A ∧ x ∈ B) ∨ (y ∈ A ∧ y ∈ B) := by tauto
    exact hm.elim (fun h => ⟨x, h⟩) (fun h => ⟨y, h⟩)
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet ht) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [ambient_boundary_rightSide_iff] at ha hb ht
    exact hside _ _ ha hb ht
  · simp only [ambient_boundary_upperSide_iff] at ha hb ht
    exact hside _ _ ha hb ht

private theorem subset_of_preconnected_of_no_interior_side {A B : Set Lattice}
    [Fintype B] (hc : (latticeGraph.induce A).Preconnected) (hi : (A ∩ B).Nonempty)
    (he : ∀ p ∈ A, east p ∈ A → rightDualSide p ∉ ambientGeneratedFaceBoundaryEdges B)
    (hn : ∀ p ∈ A, north p ∈ A → upperDualSide p ∉ ambientGeneratedFaceBoundaryEdges B) :
    A ⊆ B := by
  have hstep {x y : A} (h : (latticeGraph.induce A).Adj x y) : x.1 ∈ B ↔ y.1 ∈ B := by
    have hEast (p : Lattice) : p ∈ A → east p ∈ A → (p ∈ B ↔ east p ∈ B) := by
      intro hp hq
      have hs := he p hp hq
      rw [ambient_boundary_rightSide_iff] at hs
      tauto
    have hNorth (p : Lattice) : p ∈ A → north p ∈ A → (p ∈ B ↔ north p ∈ B) := by
      intro hp hq
      have hs := hn p hp hq
      rw [ambient_boundary_upperSide_iff] at hs
      tauto
    have hxy : ColoringAdjacent x.1 y.1 := h
    rcases hxy with hxy | hxy | hxy | hxy
    · exact hxy.symm ▸ hEast x.1 x.2 (hxy ▸ y.2)
    · exact hxy ▸ (hEast y.1 y.2 (hxy.symm ▸ x.2)).symm
    · exact hxy.symm ▸ hNorth x.1 x.2 (hxy ▸ y.2)
    · exact hxy ▸ (hNorth y.1 y.2 (hxy.symm ▸ x.2)).symm
  have hwalk {x y : A} (p : (latticeGraph.induce A).Walk x y) : x.1 ∈ B → y.1 ∈ B := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih ((hstep h).mp hx)
  obtain ⟨z, hzA, hzB⟩ := hi
  intro x hx
  obtain ⟨p⟩ := hc ⟨z, hzA⟩ ⟨x, hx⟩
  exact hwalk p hzB

/-- Membership in a primal set is constant on a connected subset of a
domain whose interior contains no exposed side of that set. -/
theorem subset_of_preconnected_of_ambient_boundary_subset {A B V : Set Lattice}
    [Fintype B] [Fintype V] (hA : A ⊆ V) (hc : (latticeGraph.induce A).Preconnected)
    (hi : (A ∩ B).Nonempty) (hB : ambientGeneratedFaceBoundaryEdges B ⊆ ambientGeneratedFaceBoundaryEdges V) :
    A ⊆ B := by
  apply subset_of_preconnected_of_no_interior_side hc hi
  · intro p hp hq he
    rcases (ambient_boundary_rightSide_iff p).mp (hB he) with h | h
    · exact h.2 (hA hq)
    · exact h.1 (hA hp)
  · intro p hp hq he
    rcases (ambient_boundary_upperSide_iff p).mp (hB he) with h | h
    · exact h.2 (hA hq)
    · exact h.1 (hA hp)

/-- Even if the exposed sides of `B` run along the boundary of `A`,
membership in `B` is constant throughout `A` as long as the remaining
exposed sides lie on its outer rectangle. -/
theorem subset_of_preconnected_of_ambient_boundary_subset_union {A B T : Set Lattice}
    [Fintype A] [Fintype B] [Fintype T] (hA : A ⊆ T) (hc : (latticeGraph.induce A).Preconnected)
    (hi : (A ∩ B).Nonempty)
    (hB : ambientGeneratedFaceBoundaryEdges B ⊆
      ambientGeneratedFaceBoundaryEdges A ∪ ambientGeneratedFaceBoundaryEdges T) : A ⊆ B := by
  apply subset_of_preconnected_of_no_interior_side hc hi
  · intro p hp hq he
    have h := hB he
    rw [Finset.mem_union, ambient_boundary_rightSide_iff, ambient_boundary_rightSide_iff] at h
    have hpT := hA hp
    have hqT := hA hq
    tauto
  · intro p hp hq he
    have h := hB he
    rw [Finset.mem_union, ambient_boundary_upperSide_iff, ambient_boundary_upperSide_iff] at h
    have hpT := hA hp
    have hqT := hA hq
    tauto

/-- Each endpoint of an exposed side has a primal corner outside the
domain, so it is observed when the domain's interior is resampled. -/
theorem not_faceCorners_subset_of_ambient_boundary {V : Set Lattice} [Fintype V]
    {e : Sym2 Lattice} (he : e ∈ ambientGeneratedFaceBoundaryEdges V) {x : Lattice}
    (hx : x ∈ e) : ¬ faceCorners x ⊆ V := by
  rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet he) with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have hm : p ∈ faceCorners x ∧ east p ∈ faceCorners x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        simp [faceCorners, east, north]
    have hside := (ambient_boundary_rightSide_iff p).mp he
    exact fun h => hside.elim (fun h' => h'.2 (h hm.2)) (fun h' => h'.1 (h hm.1))
  · have hm : p ∈ faceCorners x ∧ north p ∈ faceCorners x := by
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        simp [faceCorners, east, north]
    have hside := (ambient_boundary_upperSide_iff p).mp he
    exact fun h => hside.elim (fun h' => h'.2 (h hm.2)) (fun h' => h'.1 (h hm.1))

/-- A boundary face is incident to an exposed side of the primal set. -/
theorem exists_ambient_boundary_side_of_mem_generatedFaceBoundary {V : Set Lattice} [Fintype V]
    (v : generatedFaceDomain V) (hv : v ∈ generatedFaceBoundary V) :
    ∃ e ∈ ambientGeneratedFaceBoundaryEdges V, v.1 ∈ e := by
  let x := v.1
  obtain ⟨p, hp, hpV⟩ := v.2
  change p ∈ faceCorners x at hp
  have hsome : x ∈ V ∨ east x ∈ V ∨ north x ∈ V ∨ north (east x) ∈ V := by
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl hpV
    · exact Or.inr (Or.inl hpV)
    · exact Or.inr (Or.inr (Or.inl hpV))
    · exact Or.inr (Or.inr (Or.inr hpV))
  have hnot : ¬ (x ∈ V ∧ east x ∈ V ∧ north x ∈ V ∧ north (east x) ∈ V) := by
    intro h
    apply hv
    intro q hq
    change q ∈ faceCorners x at hq
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have hcomm : east (north x) = north (east x) := rfl
  have he : rightDualSide x ∈ ambientGeneratedFaceBoundaryEdges V ∨
      upperDualSide x ∈ ambientGeneratedFaceBoundaryEdges V ∨
      rightDualSide (north x) ∈ ambientGeneratedFaceBoundaryEdges V ∨
      upperDualSide (east x) ∈ ambientGeneratedFaceBoundaryEdges V := by
    simp only [ambient_boundary_rightSide_iff, ambient_boundary_upperSide_iff, hcomm]
    tauto
  rcases he with he | he | he | he
  · exact ⟨_, he, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨_, he, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · exact ⟨_, he, Sym2.mem_iff.mpr (Or.inl (by change x = (x.1, x.2 + 1 - 1); simp))⟩
  · exact ⟨_, he, Sym2.mem_iff.mpr (Or.inl (by change x = (x.1 + 1 - 1, x.2); simp))⟩

/-- The boundary faces of the region enclosed by a simple lattice
cycle are exactly the faces visited by that cycle. -/
theorem mem_generatedFaceBoundary_latticeCycleInterior_iff {a : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle) [Fintype (latticeCycleInterior γ)]
    (v : generatedFaceDomain (latticeCycleInterior γ)) :
    v ∈ generatedFaceBoundary (latticeCycleInterior γ) ↔ v.1 ∈ γ.support := by
  classical
  have he := ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail
  constructor
  · intro hv
    obtain ⟨e, he', hv'⟩ := exists_ambient_boundary_side_of_mem_generatedFaceBoundary v hv
    exact γ.mem_support_of_mem_edges (List.mem_toFinset.mp (he ▸ he')) hv'
  · intro hv
    obtain ⟨e, he', hv'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hγ.not_nil).mp hv
    exact not_faceCorners_subset_of_ambient_boundary (he.symm ▸ List.mem_toFinset.mpr he') hv'

/-- The exposed sides determine the finite set of primal cells. -/
theorem eq_of_ambientGeneratedFaceBoundaryEdges_eq {A V : Set Lattice} [Fintype A] [Fintype V]
    (h : ambientGeneratedFaceBoundaryEdges A = ambientGeneratedFaceBoundaryEdges V) : A = V := by
  apply eq_of_finite_rightDualSides (Set.toFinite A) (Set.toFinite V)
  intro p
  rw [← ambient_boundary_rightSide_iff, ← ambient_boundary_rightSide_iff, h]

/-- A cycle of exposed sides of a subset of a simple cycle interior
encloses only cells of the original interior. -/
theorem latticeCycleInterior_subset_of_edges_subset_boundary {a b : Lattice}
    (γ : latticeGraph.Walk a a) (hγ : γ.IsCycle)
    (δ : latticeGraph.Walk b b) (hδ : δ.IsCycle)
    {W : Set Lattice} [Fintype W] (hW : W ⊆ latticeCycleInterior γ)
    (hsub : δ.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges W) :
    latticeCycleInterior δ ⊆ latticeCycleInterior γ := by
  classical
  let V := latticeCycleInterior γ
  let B := latticeCycleInterior δ
  let A := B \ V
  let _ : Fintype V := (latticeCycleInterior_finite γ).fintype
  let _ : Fintype B := (latticeCycleInterior_finite δ).fintype
  let _ : Fintype A := ((latticeCycleInterior_finite δ).subset (Set.sdiff_subset : A ⊆ B)).fintype
  have hBW : ambientGeneratedFaceBoundaryEdges B ⊆ ambientGeneratedFaceBoundaryEdges W :=
    (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior δ hδ.isTrail).trans_le hsub
  have hside (x y : Lattice)
      (h : ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))
      (hboundary : (x ∈ B ∧ y ∉ B) ∨ (x ∉ B ∧ y ∈ B) →
        (x ∈ W ∧ y ∉ W) ∨ (x ∉ W ∧ y ∈ W)) :
      (x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V) := by
    simp only [A, Set.mem_sdiff] at h
    have hx : x ∈ W → x ∈ V := fun hx => hW hx
    have hy : y ∈ W → y ∈ V := fun hy => hW hy
    tauto
  have hAV : ambientGeneratedFaceBoundaryEdges A ⊆ ambientGeneratedFaceBoundaryEdges V := by
    intro e he
    rcases latticeEdge_eq_right_or_upper (ambient_boundary_subset_edgeSet he) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [ambient_boundary_rightSide_iff] at he ⊢
      apply hside p (east p) he
      simpa only [ambient_boundary_rightSide_iff] using fun h => hBW (x := rightDualSide p) h
    · rw [ambient_boundary_upperSide_iff] at he ⊢
      apply hside p (north p) he
      simpa only [ambient_boundary_upperSide_iff] using fun h => hBW (x := upperDualSide p) h
  have hγE : ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail
  rcases eq_empty_or_eq_cycle_edges_of_even γ hγ _ (hγE ▸ hAV)
      (sum_endpointSum_ambientGeneratedFaceBoundaryEdges A) with h | h
  · have hz : A = ∅ := by
      apply eq_of_finite_rightDualSides (Set.toFinite A) Set.finite_empty
      intro p
      rw [← ambient_boundary_rightSide_iff, h]
      simp
    intro p hp
    by_contra hpV
    exact (Set.notMem_empty p) (hz ▸ (show p ∈ A from ⟨hp, hpV⟩))
  · have he : A = V := eq_of_ambientGeneratedFaceBoundaryEdges_eq (h.trans hγE.symm)
    intro p hp
    by_contra hpV
    have hm : p ∈ V := he ▸ (show p ∈ A from ⟨hp, hpV⟩)
    exact hpV hm

/-- The primal domain bounded by a simple lattice cycle is connected
through sides of its cells. -/
theorem latticeCycleInterior_preconnected {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsCycle) : (latticeGraph.induce (latticeCycleInterior γ)).Preconnected := by
  classical
  let V := latticeCycleInterior γ
  have hV : V.Finite := latticeCycleInterior_finite γ
  let _ : Fintype V := hV.fintype
  intro u v
  let A : Set Lattice := {x | ∃ hx : x ∈ V, (latticeGraph.induce V).Reachable u ⟨x, hx⟩}
  have hA : A ⊆ V := fun _ hx => hx.choose
  have hclosed (x : Lattice) (hx : x ∈ A) (y : Lattice) (hy : y ∈ V)
      (hxy : latticeGraph.Adj x y) : y ∈ A := by
    obtain ⟨hx, hpath⟩ := hx
    exact ⟨hy, hpath.trans (show (latticeGraph.induce V).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable⟩
  let _ : Fintype A := (hV.subset hA).fintype
  have hE := ambientGeneratedFaceBoundaryEdges_subset_of_closedWithin hA hclosed
  have hγE : ambientGeneratedFaceBoundaryEdges V = γ.edges.toFinset :=
    ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail
  have heven (f : Lattice → ZMod 2) :
      ∑ e ∈ ambientGeneratedFaceBoundaryEdges A, endpointSum f e = 0 :=
    sum_endpointSum_ambientGeneratedFaceBoundaryEdges A f
  have hEq : A = V := by
    rcases eq_empty_or_eq_cycle_edges_of_even γ hγ _ (hγE ▸ hE) heven with he | he
    · have hzero : A = ∅ := by
        apply eq_of_finite_rightDualSides (Set.toFinite A) Set.finite_empty
        intro p
        rw [← ambient_boundary_rightSide_iff, he]
        simp
      have hu : u.1 ∈ A := ⟨u.2, Reachable.refl _⟩
      exact (Set.notMem_empty _ (hzero ▸ hu)).elim
    · exact eq_of_ambientGeneratedFaceBoundaryEdges_eq (he.trans hγE.symm)
  have hv : v.1 ∈ A := hEq.symm ▸ v.2
  exact hv.choose_spec

/-- Removing a boundary arc of a finite primal domain leaves a path
between its endpoints along the remaining exposed sides. -/
theorem exists_path_along_boundary_without_arc {V : Set Lattice} [Fintype V]
    {a b : Lattice} (C : latticeGraph.Walk b a) (hC : C.IsTrail)
    (hEC : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges V) :
    ∃ p : latticeGraph.Walk a b, p.IsPath ∧
      ∀ e ∈ p.edges, e ∈ ambientGeneratedFaceBoundaryEdges V ∧ e ∉ C.edges := by
  classical
  let E := ambientGeneratedFaceBoundaryEdges V \ C.edges.toFinset
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 Lattice))
  have hle : G ≤ latticeGraph := by
    intro u v huv
    exact latticeGraph.mem_edgeSet.mp (ambient_boundary_subset_edgeSet (Finset.mem_sdiff.mp huv.1).1)
  have hreach : G.Reachable a b := by
    by_contra hno
    let f (x : Lattice) : ZMod 2 := if G.Reachable a x then 1 else 0
    have hf (e : Sym2 Lattice) (he : e ∈ E) : endpointSum f e = 0 := by
      induction e using Sym2.inductionOn with
      | hf u v =>
        have hne := latticeGraph.ne_of_adj (latticeGraph.mem_edgeSet.mp
          (ambient_boundary_subset_edgeSet (Finset.mem_sdiff.mp he).1))
        have hAdj : G.Adj u v := ⟨he, hne⟩
        have hiff : G.Reachable a u ↔ G.Reachable a v :=
          ⟨fun h => h.trans hAdj.reachable, fun h => h.trans hAdj.symm.reachable⟩
        simp only [endpointSum_mk, f, hiff, DCKMOQuadParity.add_self_eq_zero]
    have hzero : ∑ e ∈ E, endpointSum f e = 0 := Finset.sum_eq_zero hf
    have hc : ∑ e ∈ C.edges.toFinset, endpointSum f e = 1 := by
      rw [sum_edges_toFinset C hC, sum_endpointSum_walk]
      simp [f, hno]
    have hsum := (Finset.sum_sdiff (f := endpointSum f) hEC).trans
      (sum_endpointSum_ambientGeneratedFaceBoundaryEdges V f)
    change (∑ e ∈ E, endpointSum f e) + (∑ e ∈ C.edges.toFinset, endpointSum f e) = 0 at hsum
    rw [hzero, hc, zero_add] at hsum
    exact one_ne_zero hsum
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨p.mapLe hle, (Walk.isPath_mapLe hle).mpr hp, ?_⟩
  intro e he
  rw [Walk.edges_mapLe_eq_edges] at he
  have hem := p.edges_subset_edgeSet he
  have hE : e ∈ E := by
    change e ∈ (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 Lattice))).edgeSet at hem
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hem
    exact hem.1
  exact ⟨(Finset.mem_sdiff.mp hE).1, fun heC => (Finset.mem_sdiff.mp hE).2 (List.mem_toFinset.mpr heC)⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
