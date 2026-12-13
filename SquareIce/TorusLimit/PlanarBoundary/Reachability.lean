import SquareIce.TorusLimit.PlanarBoundary.RootCycle
import SquareIce.TorusLimit.PlanarBoundary.Winding

/-!
# Exterior reachability of the exact planar external graph

We prove that every simple dual cycle through an external edge contains
all external edges. The winding number vanishes in the unbounded exterior
and is nonzero throughout the selected component by the jump across the
first edge. We then apply this result to the root cycle to prove reachability.
-/

set_option warningAsError true

open Set Metric Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- We order the two faces across an external edge with the component first
and the unbounded exterior second. -/
lemma exists_component_exterior_sides
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {e : Lattice × Lattice}
    (he : e ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    ∃ v w : Lattice, OddFace v ∧ DiagonalAdjacent v w ∧ e.1 + e.2 = v + w ∧
      v ∈ C.1 ∧ Pick.toReal w ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ := by
  have hr : OddFace C.representative := C.2.2.choose_spec.1
  have hF := C.finite_complementComponent_representative
  obtain ⟨v, hv, hdata⟩ :=
    (mem_planarExternalBoundary_iff_planarExteriorSideData hr hF e).mp he
  obtain ⟨w, hvw, hmid, hcut⟩ : ∃ w : Lattice, DiagonalAdjacent v w ∧
      e.1 + e.2 = v + w ∧ planarExteriorSideCut h C.representative v w := by
    rcases hdata with hne | hnw | hse | hsw
    · rcases hne.1 with rfl | rfl <;>
        exact ⟨_, Or.inl rfl, by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc], hne.2⟩
    · rcases hnw.1 with rfl | rfl <;>
        exact ⟨_, Or.inr (Or.inr (Or.inr rfl)),
          by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc]; omega, hnw.2⟩
    · rcases hse.1 with rfl | rfl <;>
        exact ⟨_, Or.inr (Or.inr (Or.inl rfl)),
          by apply Prod.ext <;> simp [add_comm, add_left_comm, add_assoc], hse.2⟩
    · rcases hsw.1 with rfl | rfl <;>
        exact ⟨_, Or.inr (Or.inl rfl),
          by apply Prod.ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc], hsw.2⟩
  rcases hcut with ⟨hvC, _, hwU⟩ | ⟨hwC, _, hvU⟩
  · exact ⟨v, w, hv, hvw, hmid, C.complementComponent_representative ▸ hvC, hwU⟩
  · exact ⟨w, v, oddFace_of_diagonal hvw hv, diagonalAdjacent_symm hvw,
      hmid.trans (add_comm v w), C.complementComponent_representative ▸ hwC, hvU⟩

/-- Both endpoints of a dual edge are adjacent to the same face in the component. -/
lemma exists_common_neighbor_of_dualBoundaryAdj {F : Set Lattice} {u z : Lattice}
    (hd : dualBoundaryAdj F u z) :
    ∃ v ∈ F, OddFace v ∧ Adjacent u v ∧ Adjacent z v := by
  obtain ⟨huz, hue, hze, v, w, hv, hw, hcut, hmid⟩ := hd
  have adjacent {a b c d : Lattice} (ha : EvenFace a) (hc : OddFace c)
      (hab : DiagonalAdjacent a b) (hcd : DiagonalAdjacent c d)
      (hs : a + b = c + d) : Adjacent a c := by
    have bound {x y u v : ℤ} (hy : y = x + 1 ∨ y = x - 1)
        (hv : v = u + 1 ∨ v = u - 1) (he : x + y = u + v) :
        x - 1 ≤ u ∧ u ≤ x + 1 := by omega
    have hx : a.1 - 1 ≤ c.1 ∧ c.1 ≤ a.1 + 1 := by
      rw [diagonalAdjacent_iff_coords] at hab hcd
      exact bound (y := b.1) (v := d.1) (by omega) (by omega) (congrArg Prod.fst hs)
    have hy : a.2 - 1 ≤ c.2 ∧ c.2 ≤ a.2 + 1 := by
      rw [diagonalAdjacent_iff_coords] at hab hcd
      exact bound (y := b.2) (v := d.2) (by omega) (by omega) (congrArg Prod.snd hs)
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hc
    rw [adjacent_iff_coords]
    omega
  rcases hcut.2 with hvF | hwF
  · exact ⟨v, hvF.1, hv, adjacent hue hv huz hcut.1 hmid,
      adjacent hze hv (diagonalAdjacent_symm huz) hcut.1 ((add_comm z u).trans hmid)⟩
  · have hmid' := hmid.trans (add_comm v w)
    exact ⟨w, hwF.1, hw, adjacent hue hw huz (diagonalAdjacent_symm hcut.1) hmid',
      adjacent hze hw (diagonalAdjacent_symm huz) (diagonalAdjacent_symm hcut.1)
        ((add_comm z u).trans hmid')⟩

namespace PlanarExternalNoncrossing

/-- Every dual-interface segment lies in the closure of the planar component
whose discrete boundary defines it. -/
lemma segment_subset_closure_planarComponent_of_dualBoundaryAdj
    {h : Lattice → ℤ} {seed u z : Lattice} (hs : OddFace seed)
    (hd : dualBoundaryAdj (complementComponent h seed) u z) :
    segment ℝ (Pick.toReal u) (Pick.toReal z) ⊆ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
  obtain ⟨v, hv, hvo, huv, hzv⟩ := exists_common_neighbor_of_dualBoundaryAdj hd
  exact (segment_subset_closedOddDiamond v
    (toReal_mem_closedOddDiamond_of_adjacent huv)
    (toReal_mem_closedOddDiamond_of_adjacent hzv)).trans
      (closedOddDiamond_subset_closure_planarComponent hs hvo hv)

end PlanarExternalNoncrossing

private lemma exists_dual_segment_of_mem_circuitBoundary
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
  have hmem := mem_walkEdges_support_getElem p k hk
  have hd : (dualBoundaryGraph (complementComponent h C.representative)).Adj
      p.support[k] p.support[k + 1] := by
    rw [C.complementComponent_representative]
    exact p.adj_of_mem_edges hmem
  exact ⟨p.support[k], p.support[k + 1], hmem,
    agreementDiagonal_of_dualBoundaryAdj_component C.2.2.choose_spec.1 hd,
    PlanarExternalNoncrossing.segment_subset_closure_planarComponent_of_dualBoundaryAdj
      C.2.2.choose_spec.1 hd, hxseg⟩

private lemma exterior_winding_eq_zero {CC : Set (ℝ × ℝ)}
    (P : Pick.LatticePolygon) (hP : P.boundary ⊆ closure CC)
    {w : Lattice} (hw : Pick.toReal w ∈ (filledPlanarRegion CC)ᶜ) :
    P.winding (Pick.toReal w) = 0 := by
  let U := connectedComponentIn (closure CC)ᶜ (Pick.toReal w)
  have hwUnbounded : ¬ Bornology.IsBounded U := fun hb => hw hb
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
  exact (Pick.winding_const_of_isPreconnected P hsub
    isPreconnected_connectedComponentIn hwU hqU).trans (hR q hqFar)

private lemma component_winding_eq_of_mem
    {h : Lattice → ℤ} (P : Pick.LatticePolygon)
    (hP : P.boundary ⊆ embeddedAgreementEdges h)
    {r v w : Lattice} (hr : OddFace r)
    (hv : v ∈ complementComponent h r) (hw : w ∈ complementComponent h r) :
    P.winding (Pick.toReal v) = P.winding (Pick.toReal w) := by
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  have hvC : Pick.toReal v ∈ CC :=
    toReal_mem_planarComponent_of_mem_complementComponent hr hv
  have hwC : Pick.toReal w ∈ CC :=
    toReal_mem_planarComponent_of_mem_complementComponent hr hw
  have hsub : CC ⊆ P.boundaryᶜ := by
    intro x hxC hxP
    exact (connectedComponentIn_subset _ _ hxC) (hP hxP)
  exact Pick.winding_const_of_isPreconnected P hsub
    isPreconnected_connectedComponentIn hvC hwC

/-- The polygon of a dual circuit lies on the agreement graph and in the
closure of the planar component. -/
lemma boundary_subset_of_dualBoundaryWalk
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice} {κ : ℤ}
    (p : (dualBoundaryGraph C.1).Walk r r)
    (cc : SignedAgreementCircuit h κ p.support) :
    (agreementCircuitPolygon cc).boundary ⊆ embeddedAgreementEdges h ∧
    (agreementCircuitPolygon cc).boundary ⊆ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)) := by
  constructor
  · intro x hx
    obtain ⟨a, b, _, ha, _, hxseg⟩ := exists_dual_segment_of_mem_circuitBoundary C p cc hx
    exact ⟨a, b, ha, hxseg⟩
  · intro x hx
    obtain ⟨a, b, _, _, hclosure, hxseg⟩ := exists_dual_segment_of_mem_circuitBoundary C p cc hx
    exact hclosure hxseg

/-- A dual circuit through an external edge has nonzero winding at every
face of the component. -/
lemma winding_ne_zero_of_mem_component
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r a b : Lattice} {κ : ℤ}
    (p : (dualBoundaryGraph C.1).Walk r r)
    (cc : SignedAgreementCircuit h κ p.support)
    (hroot : (a, b) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    (hrootEdge : s(a, b) ∈ p.edges) {v : Lattice} (hv : v ∈ C.1) :
    (agreementCircuitPolygon cc).winding (Pick.toReal v) ≠ 0 := by
  obtain ⟨hpAgreement, hpClosure⟩ := boundary_subset_of_dualBoundaryWalk C p cc
  obtain ⟨w, z, hw, hdiag, hmid, hwC, hz⟩ := exists_component_exterior_sides C hroot
  have hd := circuitDiagonal_of_mem_signedCircuit_edges p cc hrootEdge
  have hne := winding_ne_of_circuitDiagonal cc hd hdiag hw hmid
  have hconst := component_winding_eq_of_mem (agreementCircuitPolygon cc)
    hpAgreement (show OddFace C.representative from C.2.2.choose_spec.1) (v := w) (w := v)
    (by rwa [C.complementComponent_representative])
    (by rwa [C.complementComponent_representative])
  have hzero := exterior_winding_eq_zero (agreementCircuitPolygon cc) hpClosure hz
  exact fun heq => hne (hconst.trans (heq.trans hzero.symm))

namespace PlanarExternalNoncrossing

/-- A simple dual cycle through one external edge contains all external edges. -/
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
  obtain ⟨v, w, hv, hdiag, hmid, hvC, hw⟩ := exists_component_exterior_sides C hee
  by_contra hnot
  have hseg : segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆
      (agreementCircuitPolygon hcircuit).boundaryᶜ := by
    intro x hxOdd hxP
    obtain ⟨a, b, hpab, ha, _hclosure, hxEven⟩ :=
      exists_dual_segment_of_mem_circuitBoundary C p hcircuit hxP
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
  have hzero := exterior_winding_eq_zero (agreementCircuitPolygon hcircuit)
    (boundary_subset_of_dualBoundaryWalk C p hcircuit).2 hw
  exact winding_ne_zero_of_mem_component C p hcircuit hroot hrootEdge hvC (hvw.trans hzero)

end PlanarExternalNoncrossing

/-- Every literal external edge of a two-regular external graph is reachable
from an actual exterior-interface root. No global reachability premise occurs. -/
theorem planarExternalBoundary_reachable_of_isCycles
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (S : ExteriorInterfaceSeed C)
    (he : (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    (hcyc : (planarExternalBoundaryGraph C).IsCycles)
    {u z : Lattice} (hadj : (planarExternalBoundaryGraph C).Adj u z) :
    (planarExternalBoundaryGraph C).Reachable S.u u := by
  classical
  obtain ⟨q, p, _, hp, hqedges, hpedges, _⟩ :=
    exists_root_ordered_planarExternalBoundary_of_isCycles C S he hcyc
  have hrootEdge : s(S.u, S.z) ∈ p.edges :=
    hpedges.mpr (hqedges.mpr ⟨he, SimpleGraph.Reachable.refl S.u⟩)
  have hpe : s(u, z) ∈ p.edges :=
    PlanarExternalNoncrossing.mem_cycle_edges_of_external_of_external_mem C hp he hrootEdge hadj
  have hqe : s(u, z) ∈ q.edges := hpedges.mp hpe
  exact (q.takeUntil u (q.fst_mem_support_of_mem_edges hqe)).reachable

/-- The complete ordered signed external circuit now needs only the local
`IsCycles` input. Its former global `Reachable` premise is proved above. -/
theorem exists_ordered_planarExternalBoundary_of_isCycles
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (S : ExteriorInterfaceSeed C)
    (he : (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))
    (hcyc : (planarExternalBoundaryGraph C).IsCycles) :
    ∃ (p : (dualBoundaryGraph C.1).Walk S.u S.u),
      p.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal C.representative))) ∧
      SignedAgreementCircuit h (C.potential C.representative) p.support := by
  exact exists_ordered_planarExternalBoundary_of_isCycles_reachable C S he hcyc
    (fun hadj => planarExternalBoundary_reachable_of_isCycles C S he hcyc hadj)

end
end SquareIce.TorusLimit
