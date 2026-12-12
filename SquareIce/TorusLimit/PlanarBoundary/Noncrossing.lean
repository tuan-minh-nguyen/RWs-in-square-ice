import SquareIce.TorusLimit.PlanarBoundary.Reachability
import SquareIce.TorusLimit.PlanarBoundary.LocalTwoRegularity

/-!
# Noncrossing of the exterior boundary

We take a simple dual cycle through a given exterior edge. By the winding
argument in Reachability, every exterior edge belongs to this cycle.
Since a simple cycle has degree two at its vertices, we can exclude
four exterior edges meeting at one vertex. We then order the exterior edges.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Metric Filter Topology
namespace SquareIce.TorusLimit.PlanarExternalNoncrossing
open InfiniteVolume

lemma degree_eq_ncard {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

/-- Every edge of a finite even graph lies on a simple cycle. -/
lemma exists_isCycle_containing_edge_of_evenDegree
    {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (heven : ∀ v, Even (G.degree v)) {u z : V} (huz : G.Adj u z) :
    ∃ (r : V) (p : G.Walk r r), p.IsCycle ∧ s(u, z) ∈ p.edges := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let D := G.deleteEdges {s(u, z)}
  let _ : DecidableRel D.Adj := Classical.decRel _
  have huz' : u ≠ z := huz.ne
  have hedge_left (b : V) : s(u, b) = s(u, z) ↔ b = z := by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨_, hb⟩ | ⟨hu, _⟩)
      · exact hb
      · exact (huz' hu).elim
    · intro hb
      exact Or.inl ⟨rfl, hb⟩
  have hedge_right (b : V) : s(z, b) = s(u, z) ↔ b = u := by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨hz, _⟩ | ⟨_, hb⟩)
      · exact (huz' hz.symm).elim
      · exact hb
    · intro hb
      exact Or.inr ⟨rfl, hb⟩
  have hdegree_other {a : V} (hau : a ≠ u) (haz : a ≠ z) :
      D.degree a = G.degree a := by
    rw [degree_eq_ncard, degree_eq_ncard]
    congr 1
    ext b
    simp only [SimpleGraph.mem_neighborSet, D, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff]
    constructor
    · exact And.left
    · intro hab
      refine ⟨hab, ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨hau', _⟩ | ⟨haz', _⟩)
      · exact hau hau'
      · exact haz haz'
  have hdegree_u : D.degree u + 1 = G.degree u := by
    rw [degree_eq_ncard, degree_eq_ncard]
    have hset : D.neighborSet u = G.neighborSet u \ {z} := by
      ext b
      simp only [SimpleGraph.mem_neighborSet, D, SimpleGraph.deleteEdges_adj,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hab, hne⟩
        exact ⟨hab, fun hb => hne ((hedge_left b).mpr hb)⟩
      · rintro ⟨hab, hb⟩
        exact ⟨hab, fun he => hb ((hedge_left b).mp he)⟩
    rw [hset]
    exact Set.ncard_sdiff_singleton_add_one huz
  have hdegree_z : D.degree z + 1 = G.degree z := by
    rw [degree_eq_ncard, degree_eq_ncard]
    have hset : D.neighborSet z = G.neighborSet z \ {u} := by
      ext b
      simp only [SimpleGraph.mem_neighborSet, D, SimpleGraph.deleteEdges_adj,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hab, hne⟩
        exact ⟨hab, fun hb => hne ((hedge_right b).mpr hb)⟩
      · rintro ⟨hab, hb⟩
        exact ⟨hab, fun he => hb ((hedge_right b).mp he)⟩
    rw [hset]
    exact Set.ncard_sdiff_singleton_add_one huz.symm
  have hodd_u : Odd (D.degree u) := by
    rw [← Nat.not_even_iff_odd]
    have hp : Even (D.degree u + 1) := by rw [hdegree_u]; exact heven u
    exact Nat.even_add_one.mp hp
  have hodd_z : Odd (D.degree z) := by
    rw [← Nat.not_even_iff_odd]
    have hp : Even (D.degree z + 1) := by rw [hdegree_z]; exact heven z
    exact Nat.even_add_one.mp hp
  have hreach : D.Reachable u z := by
    let c := D.connectedComponentMk u
    let A := c.toSimpleGraph
    let _ : DecidableRel A.Adj := Classical.decRel _
    have hu : u ∈ c.supp := by rw [c.mem_supp_iff]
    let uc : c := ⟨u, hu⟩
    have hsub (w : c) : D.neighborSet w.1 ⊆ c.supp := by
      intro b hb
      exact c.mem_supp_of_adj_mem_supp w.2 hb
    have hdeg (w : c) : A.degree w = D.degree w.1 :=
      degree_induce_of_neighborSet_subset_local w (hsub w)
    have huOdd : Odd (A.degree uc) := by rw [hdeg]; exact hodd_u
    obtain ⟨w, hww, hwOdd⟩ := A.exists_ne_odd_degree_of_exists_odd_degree uc huOdd
    have hwu : w.1 ≠ u := by
      intro he
      exact hww (Subtype.ext he)
    by_cases hwz : w.1 = z
    · have hwmem : w.1 ∈ c.supp := w.2
      have hz : z ∈ c.supp := by simpa only [hwz] using hwmem
      have hr : D.Reachable z u := SimpleGraph.ConnectedComponent.eq.mp
        ((c.mem_supp_iff z).mp hz)
      exact hr.symm
    · have hdegree : D.degree w.1 = G.degree w.1 := hdegree_other hwu hwz
      have hwEven : Even (A.degree w) := by rw [hdeg, hdegree]; exact heven w.1
      exact ((Nat.not_even_iff_odd.mpr hwOdd) hwEven).elim
  exact SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨huz, hreach⟩

/-- Each edge in the dual interface of a finite set lies on a simple cycle. -/
lemma exists_dualBoundary_cycle_containing_edge
    {F : Set Lattice} (hF : F.Finite) {u z : Lattice}
    (he : (dualBoundaryGraph F).Adj u z) :
    ∃ (r : Lattice) (p : (dualBoundaryGraph F).Walk r r),
      p.IsCycle ∧ s(u, z) ∈ p.edges := by
  classical
  let G := dualBoundaryGraph F
  let H := G.induce G.support
  let _ : Finite G.support := (dualBoundaryGraph_support_finite hF).to_subtype
  let _ : Fintype G.support := Fintype.ofFinite _
  let _ : H.LocallyFinite := fun _ => Fintype.ofFinite _
  let _ : DecidableRel H.Adj := Classical.decRel _
  let us : G.support := ⟨u, he.left_mem_support⟩
  let zs : G.support := ⟨z, he.right_mem_support⟩
  have hAdj : H.Adj us zs := he
  have heven (v : G.support) : Even (H.degree v) := by
    have hdeg : H.degree v = G.degree v.1 :=
      degree_induce_of_neighborSet_subset_local v (G.neighborSet_subset_support v.1)
    rw [hdeg]
    exact even_degree_dualBoundaryGraph_all F v.1
  obtain ⟨r, p, hp, hpEdge⟩ := exists_isCycle_containing_edge_of_evenDegree H heven hAdj
  let inc : H →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨inc r, p.map inc, hp.map (fun _ _ h => Subtype.val_injective h), ?_⟩
  rw [SimpleGraph.Walk.edges_map]
  exact List.mem_map.mpr ⟨s(us, zs), hpEdge, rfl⟩

/-- A genuine external edge lies on a simple cycle of the full finite dual
interface. -/
lemma exists_dualBoundary_cycle_containing_externalEdge
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {u z : Lattice}
    (he : (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    ∃ (r : Lattice) (p : (dualBoundaryGraph C.1).Walk r r),
      p.IsCycle ∧ s(u, z) ∈ p.edges :=
  exists_dualBoundary_cycle_containing_edge C.2.1 (planarExternalBoundaryGraph_adj_dual C he)

/-- The actual external graph of every bounded odd component is two-regular on
its support. A four-ray cross is impossible: any dual cycle through one ray
would contain the other three as well, contradicting cycle simplicity. -/
theorem planarExternalBoundaryGraph_isCycles
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    (planarExternalBoundaryGraph C).IsCycles := by
  classical
  rw [PlanarExternalLocal.planarExternalBoundaryGraph_isCycles_iff_no_four_ray_cross]
  intro u hcross
  obtain ⟨r, p, hp, hpEdge⟩ :=
    exists_dualBoundary_cycle_containing_externalEdge C hcross.1
  have hmem {a b : Lattice}
      (he : (a, b) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative))) : s(a, b) ∈ p.edges :=
    mem_cycle_edges_of_external_of_external_mem C hp hcross.1 hpEdge he
  have hne := hmem hcross.1
  have hnw := hmem hcross.2.1
  have hsw := hmem hcross.2.2.1
  have hse := hmem hcross.2.2.2
  have huSupport : u ∈ p.support := p.fst_mem_support_of_mem_edges hpEdge
  have htwo := hp.ncard_neighborSet_toSubgraph_eq_two huSupport
  let T : Finset Lattice :=
    {u + (1, 1), u + (-1, 1), u + (-1, -1), u + (1, -1)}
  have hTsub : (T : Set Lattice) ⊆ p.toSubgraph.neighborSet u := by
    intro z hz
    simp only [T, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hne
    · exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hnw
    · exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hsw
    · exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hse
  have hfin : (p.toSubgraph.neighborSet u).Finite := by
    apply (List.finite_toSet p.support).subset
    intro z hz
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hz.symm)
  have hle := Set.ncard_le_ncard hTsub hfin
  rw [Set.ncard_coe_finset, htwo] at hle
  norm_num [T, Prod.ext_iff] at hle

/-- Unconditional exterior reachability, now that the external graph itself is
proved to consist of cycles. -/
theorem planarExternalBoundary_reachable
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (S : ExteriorInterfaceSeed C)
    (he : (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    {u z : Lattice} (hadj : (planarExternalBoundaryGraph C).Adj u z) :
    (planarExternalBoundaryGraph C).Reachable S.u u :=
  planarExternalBoundary_reachable_of_isCycles C S he
    (planarExternalBoundaryGraph_isCycles C) hadj

/-- Unconditional ordered signed exterior circuit for an actual finite
component and one of its genuine exterior-interface seeds. -/
theorem exists_ordered_planarExternalBoundary
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (S : ExteriorInterfaceSeed C)
    (he : (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    ∃ (p : (dualBoundaryGraph C.1).Walk S.u S.u),
      p.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative))) ∧
      SignedAgreementCircuit h (C.potential C.representative) p.support :=
  exists_ordered_planarExternalBoundary_of_isCycles C S he
    (planarExternalBoundaryGraph_isCycles C)

end SquareIce.TorusLimit.PlanarExternalNoncrossing
