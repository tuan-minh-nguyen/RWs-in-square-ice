import SquareIce.TorusLimit.PlanarExternalExteriorSides
import SquareIce.TorusLimit.DualBoundarySignedCircuit

/-!
# Ordered circuits of an exact planar external boundary

The external graph below contains precisely the literal planar external edges.
If it is two-regular and its external edges are reachable from an actual exterior
interface root, then the root component is a simple cycle.  We construct that
cycle, prove exact edge exhaustion, and convert it to the native signed
agreement-circuit carrier.  The two graph/geometric inputs are stated
explicitly: this module does not assert the degree-four planar argument or the
global exterior-reachability argument.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- The simple graph whose ordered adjacency is the literal planar external
boundary of an actual bounded odd component. -/
def planarExternalBoundaryGraph {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    SimpleGraph Lattice where
  Adj u z := (u, z) ∈ planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative))
  symm := ⟨fun {_ _} he => planarExternalBoundaryEdges_swap he⟩
  loopless := ⟨by
    intro u he
    have hd := mem_dualBoundaryGraph_of_mem_planarExternalBoundary
      C.2.2.choose_spec.1 he
    exact hd.ne rfl⟩

@[simp] lemma planarExternalBoundaryGraph_adj {h : Lattice → ℤ}
    {C : BoundedOddComponent h} {u z : Lattice} :
    (planarExternalBoundaryGraph C).Adj u z ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := Iff.rfl

/-- Every literal external edge is an edge of the component's dual interface. -/
lemma planarExternalBoundaryGraph_adj_dual {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {u z : Lattice}
    (he : (planarExternalBoundaryGraph C).Adj u z) :
    (dualBoundaryGraph C.1).Adj u z := by
  have hd := mem_dualBoundaryGraph_of_mem_planarExternalBoundary
    C.2.2.choose_spec.1 he
  change (dualBoundaryGraph (complementComponent h C.representative)).Adj u z at hd
  rwa [C.complementComponent_representative] at hd

/-- Inclusion of the literal external graph into the actual dual interface. -/
def planarExternalBoundaryGraphToDual {h : Lattice → ℤ}
    (C : BoundedOddComponent h) : planarExternalBoundaryGraph C →g dualBoundaryGraph C.1 where
  toFun := id
  map_rel' := planarExternalBoundaryGraph_adj_dual C

private lemma reachable_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (hr : G.Reachable a b) (ha : a ∈ G.support) : b ∈ G.support := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih hadj.right_mem_support

private lemma external_support_finite {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    (planarExternalBoundaryGraph C).support.Finite := by
  let E := planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative))
  have hb : Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative)) :=
    isBounded_planarComponent_of_finite_complementComponent h
      C.2.2.choose_spec.1 C.finite_complementComponent_representative
  have hE : E.Finite := planarExternalBoundaryEdges_finite hb
  have hend : ((Prod.fst '' E) ∪ (Prod.snd '' E)).Finite :=
    (hE.image Prod.fst).union (hE.image Prod.snd)
  apply hend.subset
  intro u hu
  obtain ⟨z, hz⟩ := hu
  exact Or.inl ⟨(u, z), hz, rfl⟩

private lemma isCycles_induce_component {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (c : G.ConnectedComponent)
    (hcyc : G.IsCycles) : c.toSimpleGraph.IsCycles := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  have hw' : G.Adj v.1 w.1 := hw
  have hn : (G.neighborSet v.1).Nonempty := ⟨w.1, hw'⟩
  rw [← hcyc hn]
  apply Set.ncard_congr (fun a _ => a.1)
  · intro a ha
    exact ha
  · intro a b _ _ hab
    exact Subtype.ext hab
  · intro b hb
    let a : c := ⟨b, c.mem_supp_of_adj_mem_supp v.2 hb⟩
    exact ⟨a, hb, rfl⟩

/-- Construct one ordered simple cycle spanning the literal planar external
boundary.  `hcyc` is precisely the missing local two-regularity/degree-four
interface; `hreach` is precisely the missing global exterior-reachability
interface.  No hole-enclosing dual cycle is substituted for either input. -/
theorem exists_ordered_planarExternalBoundary_of_isCycles_reachable
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (S : ExteriorInterfaceSeed C)
    (he : (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    (hcyc : (planarExternalBoundaryGraph C).IsCycles)
    (hreach : ∀ {u z : Lattice}, (planarExternalBoundaryGraph C).Adj u z →
      (planarExternalBoundaryGraph C).Reachable S.u u) :
    ∃ (p : (dualBoundaryGraph C.1).Walk S.u S.u),
      p.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative))) ∧
      SignedAgreementCircuit h (C.potential C.representative) p.support := by
  classical
  let G := planarExternalBoundaryGraph C
  let c : G.ConnectedComponent := G.connectedComponentMk S.u
  have huG : (planarExternalBoundaryGraph C).Adj S.u S.z := he
  have hu : S.u ∈ c.supp := by
    rw [c.mem_supp_iff]
  have hz : S.z ∈ c.supp := c.mem_supp_of_adj_mem_supp hu huG
  have hsub : c.supp ⊆ G.support := by
    intro v hv
    apply reachable_mem_support (G := G) _ huG.left_mem_support
    have hr : G.Reachable v S.u := by
      apply SimpleGraph.ConnectedComponent.eq.mp
      exact (c.mem_supp_iff v).mp hv
    exact hr.symm
  let _ : Finite c := (external_support_finite C).subset hsub |>.to_subtype
  let _ : c.toSimpleGraph.LocallyFinite := fun _ => Fintype.ofFinite _
  let x : c := ⟨S.u, hu⟩
  let z : c := ⟨S.z, hz⟩
  let c' : c.toSimpleGraph.ConnectedComponent := c.toSimpleGraph.connectedComponentMk x
  have hx' : x ∈ c'.supp := by rw [c'.mem_supp_iff]
  have hneigh : (c.toSimpleGraph.neighborSet x).Nonempty := ⟨z, huG⟩
  have hcyc' : c.toSimpleGraph.IsCycles := isCycles_induce_component c hcyc
  obtain ⟨p, hp, hverts⟩ :=
    SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      hcyc' hx' hneigh
  let inc : c.toSimpleGraph →g G := c.toSimpleGraph_hom
  let q : G.Walk S.u S.u := p.map inc
  have hq : q.IsCycle := hp.map Subtype.val_injective
  have hmem (v : c) : v ∈ p.toSubgraph.verts := by
    rw [hverts, c'.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.ConnectedComponent.connected_toSimpleGraph c).preconnected v x)
  have hmember {a b : c} (hab : G.Adj a.1 b.1) : s(a.1, b.1) ∈ q.edges := by
    have hpAdj : p.toSubgraph.Adj a b :=
      (hp.adj_toSubgraph_iff_of_isCycles hcyc' (hmem a) b).mpr hab
    have hpEdge := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hpAdj
    change s(a.1, b.1) ∈ (p.map inc).edges
    rw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨s(a, b), hpEdge, rfl⟩
  have hcovers {a b : Lattice} (hab : G.Adj a b) : s(a, b) ∈ q.edges := by
    have hra : G.Reachable S.u a := hreach hab
    have hr : G.Reachable a S.u := hra.symm
    have ha : a ∈ c.supp := (c.mem_supp_iff a).mpr
      (SimpleGraph.ConnectedComponent.eq.mpr hr)
    have hb : b ∈ c.supp := c.mem_supp_of_adj_mem_supp ha hab
    exact hmember (a := (⟨a, ha⟩ : c)) (b := (⟨b, hb⟩ : c)) hab
  have hqedges {a b : Lattice} : s(a, b) ∈ q.edges ↔ G.Adj a b := by
    constructor
    · intro hab
      exact q.adj_of_mem_edges hab
    · exact hcovers
  let qd := q.map (planarExternalBoundaryGraphToDual C)
  have hqd : qd.IsCycle := hq.map (fun _ _ h => h)
  have hsupport : SignedAgreementCircuit h (evenSpin h S.u) qd.support :=
    signedAgreementCircuit_support_of_dualBoundaryCycle C hqd
  have hsign : C.potential C.representative = evenSpin h S.u := by
    have hconst : C.potential S.v = C.potential C.representative := by
      unfold BoundedOddComponent.potential
      apply componentPotential_eq_seed_of_mem_actual
        (componentPotential_gradient h C.representative
          C.finite_complementComponent_representative)
      rw [C.complementComponent_representative]
      exact S.inside
    exact hconst.symm.trans S.potential_v
  have hsign' : SignedAgreementCircuit h (C.potential C.representative) qd.support := by
    rw [hsign]
    exact hsupport
  refine ⟨qd, hqd, ?_, hsign'⟩
  intro a b
  have hqd_edges : s(a, b) ∈ qd.edges ↔ s(a, b) ∈ q.edges := by
    change s(a, b) ∈ (q.map (planarExternalBoundaryGraphToDual C)).edges ↔ _
    rw [SimpleGraph.Walk.edges_map]
    change s(a, b) ∈ List.map (Sym2.map (id : Lattice → Lattice)) q.edges ↔ _
    rw [Sym2.map_id, List.map_id]
  change s(a, b) ∈ qd.edges ↔ G.Adj a b
  exact hqd_edges.trans hqedges

end
end SquareIce.TorusLimit
