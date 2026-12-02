import SquareIce.TorusLimit.PlanarExternalReachability
import SquareIce.TorusLimit.PlanarExternalLocalTwoRegularity

/-!
# Noncrossing of the exact planar external boundary

A finite even graph has a simple cycle through every prescribed edge. Apply
this to the full dual interface through a genuine external edge. Winding jump,
unbounded-exterior zero winding and transverse midpoint uniqueness then force
every external edge onto that cycle. Consequently a simple cycle through one
ray of a putative four-ray cross would have four neighbours at the crossing
vertex, which is impossible. This discharges the literal external `IsCycles`
premise for every actual bounded odd component, including all orientations and
components with holes, without renaming it as a new hypothesis.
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

/-- Every dual-interface segment lies in the closure of the planar component
whose discrete boundary defines it. -/
lemma segment_subset_closure_planarComponent_of_dualBoundaryAdj
    {h : Lattice → ℤ} {seed u z : Lattice} (hs : OddFace seed)
    (hd : dualBoundaryAdj (complementComponent h seed) u z) :
    segment ℝ (Pick.toReal u) (Pick.toReal z) ⊆ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
  obtain ⟨huz, hue, hze, v, w, hv, hw, hcut, hmid⟩ := hd
  have hvodd : OddFace v := hv
  have hwodd : OddFace w := hw
  obtain ⟨a, ha⟩ := hue
  obtain ⟨b, hb⟩ := hv
  have hvw := hcut.1
  rw [diagonalAdjacent_iff_coords] at huz hvw
  have hs1 : u.1 + z.1 = v.1 + w.1 := congrArg Prod.fst hmid
  have hs2 : u.2 + z.2 = v.2 + w.2 := congrArg Prod.snd hmid
  have huv : Adjacent u v := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have huw : Adjacent u w := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have hzv : Adjacent z v := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have hzw : Adjacent z w := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  intro q hq
  rcases hcut.2 with hside | hside
  · exact closedOddDiamond_subset_closure_planarComponent hs hvodd hside.1
      (segment_subset_closedOddDiamond v
        (toReal_mem_closedOddDiamond_of_adjacent huv)
        (toReal_mem_closedOddDiamond_of_adjacent hzv) hq)
  · exact closedOddDiamond_subset_closure_planarComponent hs hwodd hside.1
      (segment_subset_closedOddDiamond w
        (toReal_mem_closedOddDiamond_of_adjacent huw)
        (toReal_mem_closedOddDiamond_of_adjacent hzw) hq)

/-- A genuine external edge lies on a simple cycle of the full finite dual
interface. No cycle property of the external subgraph is assumed. -/
lemma exists_dualBoundary_cycle_containing_externalEdge
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {u z : Lattice}
    (he : (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    ∃ (r : Lattice) (p : (dualBoundaryGraph C.1).Walk r r),
      p.IsCycle ∧ s(u, z) ∈ p.edges := by
  classical
  let G := dualBoundaryGraph C.1
  let H := G.induce G.support
  let _ : Finite G.support := (dualBoundaryGraph_support_finite C.2.1).to_subtype
  let _ : Fintype G.support := Fintype.ofFinite _
  let _ : H.LocallyFinite := fun _ => Fintype.ofFinite _
  let _ : DecidableRel H.Adj := Classical.decRel _
  have huDual : G.Adj u z := by
    exact planarExternalBoundaryGraph_adj_dual C he
  let us : G.support := ⟨u, huDual.left_mem_support⟩
  let zs : G.support := ⟨z, huDual.right_mem_support⟩
  have hAdj : H.Adj us zs := huDual
  have heven (v : G.support) : Even (H.degree v) := by
    have hdeg : H.degree v = G.degree v.1 :=
      degree_induce_of_neighborSet_subset_local v (G.neighborSet_subset_support v.1)
    rw [hdeg]
    exact even_degree_dualBoundaryGraph_all C.1 v.1
  obtain ⟨r, p, hp, hpEdge⟩ := exists_isCycle_containing_edge_of_evenDegree H heven hAdj
  let inc : H →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨inc r, p.map inc, hp.map (fun _ _ h => Subtype.val_injective h), ?_⟩
  rw [SimpleGraph.Walk.edges_map]
  exact List.mem_map.mpr ⟨s(us, zs), hpEdge, rfl⟩

private lemma nc_agreement_of_consecutivePair_signedCircuit
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : ConsecutivePair γ u z) : AgreementDiagonal h u z := by
  obtain ⟨pre, post, rfl⟩ := hp
  exact (List.isChain_cons_cons.mp C.path.2.right_of_append).1

private lemma nc_circuitDiagonal_of_mem_signedCircuit_edges
    {G : SimpleGraph Lattice} {r : Lattice}
    {h : Lattice → ℤ} {κ : ℤ}
    (p : G.Walk r r) (C : SignedAgreementCircuit h κ p.support)
    {u z : Lattice} (he : s(u, z) ∈ p.edges) :
    CircuitDiagonal h p.support u z := by
  change s(u, z) ∈ List.map SimpleGraph.Dart.edge p.darts at he
  obtain ⟨d, hd, hed⟩ := List.mem_map.mp he
  rw [SimpleGraph.dart_edge_eq_mk'_iff'] at hed
  rcases hed with ⟨hu, hz⟩ | ⟨hu, hz⟩
  · subst u
    subst z
    have hp : ConsecutivePair p.support d.fst d.snd := by
      obtain ⟨pre, post, heq⟩ := p.mem_darts_iff_fst_snd_infix_support.mp hd
      rw [List.append_assoc] at heq
      exact ⟨pre, post, by simpa only [List.cons_append, List.nil_append] using heq.symm⟩
    exact ⟨nc_agreement_of_consecutivePair_signedCircuit C hp, Or.inl hp⟩
  · subst u
    subst z
    have hp : ConsecutivePair p.support d.fst d.snd := by
      obtain ⟨pre, post, heq⟩ := p.mem_darts_iff_fst_snd_infix_support.mp hd
      rw [List.append_assoc] at heq
      exact ⟨pre, post, by simpa only [List.cons_append, List.nil_append] using heq.symm⟩
    exact ⟨agreementDiagonal_symm (nc_agreement_of_consecutivePair_signedCircuit C hp),
      Or.inr hp⟩

private lemma nc_mem_walkEdges_support_getElem
    {V : Type*} {G : SimpleGraph V} {r : V} (p : G.Walk r r)
    (k : ℕ) (hk : k + 1 < p.support.length) :
    s(p.support[k], p.support[k + 1]) ∈ p.edges := by
  have hklen : k < p.length := by
    rw [SimpleGraph.Walk.length_support] at hk
    omega
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  refine ⟨k, hklen, ?_⟩
  rw [p.getVert_eq_support_getElem hklen.le,
    p.getVert_eq_support_getElem (by omega : k + 1 ≤ p.length)]

private lemma nc_exists_dual_segment_of_mem_circuitBoundary
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice} {κ : ℤ}
    (p : (dualBoundaryGraph C.1).Walk r r)
    (CC : SignedAgreementCircuit h κ p.support)
    {x : ℝ × ℝ} (hx : x ∈ (agreementCircuitPolygon CC).boundary) :
    ∃ a b : Lattice, s(a, b) ∈ p.edges ∧ AgreementDiagonal h a b ∧
      segment ℝ (Pick.toReal a) (Pick.toReal b) ⊆ closure
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) ∧
      x ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) := by
  obtain ⟨k, hk, hxseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary CC hx
  have hmem := nc_mem_walkEdges_support_getElem p k hk
  have hd : (dualBoundaryGraph (complementComponent h C.representative)).Adj
      p.support[k] p.support[k + 1] := by
    rw [C.complementComponent_representative]
    exact p.adj_of_mem_edges hmem
  exact ⟨p.support[k], p.support[k + 1], hmem,
    agreementDiagonal_of_dualBoundaryAdj_component C.2.2.choose_spec.1 hd,
    segment_subset_closure_planarComponent_of_dualBoundaryAdj
      C.2.2.choose_spec.1 hd, hxseg⟩

private lemma nc_exists_component_exterior_sides
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {e : Lattice × Lattice}
    (he : e ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    ∃ v w : Lattice, OddFace v ∧ OddFace w ∧ DiagonalAdjacent v w ∧
      e.1 + e.2 = v + w ∧
      ((v ∈ C.1 ∧ w ∉ C.1 ∧
        Pick.toReal w ∈ (filledPlanarRegion
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative)))ᶜ) ∨
       (w ∈ C.1 ∧ v ∉ C.1 ∧
        Pick.toReal v ∈ (filledPlanarRegion
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative)))ᶜ)) := by
  have hr : OddFace C.representative := C.2.2.choose_spec.1
  have hF := C.finite_complementComponent_representative
  obtain ⟨v, hv, hdata⟩ :=
    (mem_planarExternalBoundary_iff_planarExteriorSideData hr hF e).mp he
  have finish {w : Lattice} (hvw : DiagonalAdjacent v w)
      (hmid : e.1 + e.2 = v + w) (hcut : planarExteriorSideCut h C.representative v w) :
      ∃ v w : Lattice, OddFace v ∧ OddFace w ∧ DiagonalAdjacent v w ∧
        e.1 + e.2 = v + w ∧
        ((v ∈ C.1 ∧ w ∉ C.1 ∧
          Pick.toReal w ∈ (filledPlanarRegion
            (connectedComponentIn (embeddedAgreementEdges h)ᶜ
              (Pick.toReal C.representative)))ᶜ) ∨
         (w ∈ C.1 ∧ v ∉ C.1 ∧
          Pick.toReal v ∈ (filledPlanarRegion
            (connectedComponentIn (embeddedAgreementEdges h)ᶜ
              (Pick.toReal C.representative)))ᶜ)) := by
    refine ⟨v, w, hv, oddFace_of_diagonal hvw hv, hvw, hmid, ?_⟩
    rcases hcut with ⟨hvC, hwC, hwU⟩ | ⟨hwC, hvC, hvU⟩
    · left
      exact ⟨C.complementComponent_representative ▸ hvC,
        C.complementComponent_representative ▸ hwC, hwU⟩
    · right
      exact ⟨C.complementComponent_representative ▸ hwC,
        C.complementComponent_representative ▸ hvC, hvU⟩
  rcases hdata with hne | hnw | hse | hsw
  · rcases hne.1 with rfl | rfl
    · exact finish (Or.inl rfl)
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]) hne.2
    · exact finish (Or.inl rfl)
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]) hne.2
  · rcases hnw.1 with rfl | rfl
    · exact finish (Or.inr (Or.inr (Or.inr rfl)))
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]; omega) hnw.2
    · exact finish (Or.inr (Or.inr (Or.inr rfl)))
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]; omega) hnw.2
  · rcases hse.1 with rfl | rfl
    · exact finish (Or.inr (Or.inr (Or.inl rfl)))
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]) hse.2
    · exact finish (Or.inr (Or.inr (Or.inl rfl)))
        (by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]) hse.2
  · rcases hsw.1 with rfl | rfl
    · exact finish (Or.inr (Or.inl rfl))
        (by apply Prod.ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]) hsw.2
    · exact finish (Or.inr (Or.inl rfl))
        (by apply Prod.ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]) hsw.2

private lemma nc_exterior_winding_eq_zero {CC : Set (ℝ × ℝ)}
    (P : Pick.LatticePolygon) (hP : P.boundary ⊆ closure CC)
    {w : Lattice} (hw : Pick.toReal w ∈ (filledPlanarRegion CC)ᶜ) :
    P.winding (Pick.toReal w) = 0 := by
  let U := connectedComponentIn (closure CC)ᶜ (Pick.toReal w)
  have hwUnbounded : ¬ Bornology.IsBounded U := by
    intro hb
    exact hw hb
  have hwCompl : Pick.toReal w ∈ (closure CC)ᶜ := by
    intro hwc
    exact hw (closure_subset_filledPlanarRegion hwc)
  obtain ⟨R, hR⟩ := Pick.winding_zero_on_cobounded P
  have hns : ¬ U ⊆ Metric.closedBall 0 R := by
    intro hs
    exact hwUnbounded (isBounded_closedBall.subset hs)
  obtain ⟨q, hqU, hqBall⟩ := Set.not_subset.mp hns
  have hqFar : R < ‖q‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hqBall
  have hsub : U ⊆ P.boundaryᶜ := by
    intro x hxU hxP
    exact (connectedComponentIn_subset _ _ hxU) (hP hxP)
  have hwU : Pick.toReal w ∈ U := mem_connectedComponentIn hwCompl
  have hwq := Pick.winding_const_of_isPreconnected P hsub
    isPreconnected_connectedComponentIn hwU hqU
  exact hwq.trans (hR q hqFar)

private lemma nc_component_winding_eq_of_mem
    {h : Lattice → ℤ} (P : Pick.LatticePolygon)
    (hP : P.boundary ⊆ embeddedAgreementEdges h)
    {r v w : Lattice} (hr : OddFace r)
    (hv : v ∈ complementComponent h r) (hw : w ∈ complementComponent h r) :
    P.winding (Pick.toReal v) = P.winding (Pick.toReal w) := by
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  have hvC : Pick.toReal v ∈ CC := toReal_mem_planarComponent_of_mem_complementComponent hr hv
  have hwC : Pick.toReal w ∈ CC := toReal_mem_planarComponent_of_mem_complementComponent hr hw
  have hsub : CC ⊆ P.boundaryᶜ := by
    intro x hxC hxP
    exact (connectedComponentIn_subset _ _ hxC) (hP hxP)
  exact Pick.winding_const_of_isPreconnected P hsub
    isPreconnected_connectedComponentIn hvC hwC

/-- A simple dual cycle through one genuine external edge exhausts the whole
external boundary. The proof uses only agreement/closure of arbitrary dual
edges; it does not assume external two-regularity or reachability. -/
theorem mem_cycle_edges_of_external_of_external_mem
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r a b : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (hroot : (a, b) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    (hrootEdge : s(a, b) ∈ p.edges)
    {u z : Lattice} (hee : (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) : s(u, z) ∈ p.edges := by
  classical
  let hcircuit := signedAgreementCircuit_support_of_dualBoundaryCycle C hp
  have hpAgreement : (agreementCircuitPolygon hcircuit).boundary ⊆ embeddedAgreementEdges h := by
    intro x hx
    obtain ⟨a, b, _hpab, ha, _hclosure, hxseg⟩ :=
      nc_exists_dual_segment_of_mem_circuitBoundary C p hcircuit hx
    exact ⟨a, b, ha, hxseg⟩
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ
    (Pick.toReal C.representative)
  have hpClosure : (agreementCircuitPolygon hcircuit).boundary ⊆ closure CC := by
    intro x hx
    obtain ⟨a, b, _hpab, _ha, hclosure, hxseg⟩ :=
      nc_exists_dual_segment_of_mem_circuitBoundary C p hcircuit hx
    exact hclosure hxseg
  have hinner (v : Lattice) (hv : v ∈ C.1) :
      (agreementCircuitPolygon hcircuit).winding (Pick.toReal v) ≠ 0 := by
    have hd := nc_circuitDiagonal_of_mem_signedCircuit_edges p hcircuit hrootEdge
    obtain ⟨v₀, w₀, hv₀, hw₀, hdiag, hmid, hsides⟩ :=
      nc_exists_component_exterior_sides C hroot
    have hne := winding_ne_of_circuitDiagonal hcircuit hd hdiag hv₀ hmid
    have hzero {a : Lattice} (ha : Pick.toReal a ∈ (filledPlanarRegion CC)ᶜ) :
        (agreementCircuitPolygon hcircuit).winding (Pick.toReal a) = 0 :=
      nc_exterior_winding_eq_zero (agreementCircuitPolygon hcircuit) hpClosure ha
    have hvC : v ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    rcases hsides with hs | hs
    · have hv₀C : v₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := nc_component_winding_eq_of_mem
        (agreementCircuitPolygon hcircuit) hpAgreement C.2.2.choose_spec.1 hv₀C hvC
      rw [← hconst]
      have hw₀zero := hzero hs.2.2
      intro hv₀zero
      exact hne (hv₀zero.trans hw₀zero.symm)
    · have hw₀C : w₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := nc_component_winding_eq_of_mem
        (agreementCircuitPolygon hcircuit) hpAgreement C.2.2.choose_spec.1 hw₀C hvC
      rw [← hconst]
      have hv₀zero := hzero hs.2.2
      intro hw₀zero
      exact hne (hv₀zero.trans hw₀zero.symm)
  obtain ⟨v, w, hv, hw, hdiag, hmid, hsides⟩ := nc_exists_component_exterior_sides C hee
  by_contra hnot
  have hseg : segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆
      (agreementCircuitPolygon hcircuit).boundaryᶜ := by
    intro x hxOdd hxP
    obtain ⟨a, b, hpab, ha, _hclosure, hxEven⟩ :=
      nc_exists_dual_segment_of_mem_circuitBoundary C p hcircuit hxP
    have hsum : a + b = v + w := even_odd_segment_intersection_eq_midpoint
      ha.1 ha.2.1 hdiag hv ⟨hxEven, hxOdd⟩
    have hpairs := eq_or_swap_of_diagonal_midpoint ha.1 hee.1.1
      ha.2.1 hee.1.2.1 (hsum.trans hmid.symm)
    apply hnot
    rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change a = u at h1
      change b = z at h2
      rw [h1, h2] at hpab
      exact hpab
    · change a = z at h1
      change b = u at h2
      rw [h1, h2, Sym2.eq_swap] at hpab
      exact hpab
  have hvw := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon hcircuit)
    hseg (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hzero {a : Lattice} (ha : Pick.toReal a ∈ (filledPlanarRegion CC)ᶜ) :
      (agreementCircuitPolygon hcircuit).winding (Pick.toReal a) = 0 :=
    nc_exterior_winding_eq_zero (agreementCircuitPolygon hcircuit) hpClosure ha
  rcases hsides with hs | hs
  · exact hinner v hs.1 (hvw.trans (hzero hs.2.2))
  · exact hinner w hs.1 (hvw.symm.trans (hzero hs.2.2))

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
