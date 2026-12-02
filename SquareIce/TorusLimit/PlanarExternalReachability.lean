import SquareIce.TorusLimit.PlanarExternalRootCycle
import SquareIce.TorusLimit.PlanarExternalWinding

/-!
# Exterior reachability of the exact planar external graph

The root circuit supplied by `PlanarExternalRootCycle` has a native simple
Jordan polygon. Every external side in the unbounded filled-region complement
has winding zero. Every side in the selected planar component has the root
inner winding, which is nonzero by the single-edge jump. A second external
component would join these different winding classes without crossing the
root polygon, which is impossible. Thus all external edges lie on the root
walk, proving the actual graph `Reachable` input rather than assuming it.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Metric Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

private lemma agreement_of_consecutivePair_signedCircuit
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : ConsecutivePair γ u z) : AgreementDiagonal h u z := by
  obtain ⟨pre, post, rfl⟩ := hp
  exact (List.isChain_cons_cons.mp C.path.2.right_of_append).1

private lemma circuitDiagonal_of_mem_signedCircuit_edges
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
    exact ⟨agreement_of_consecutivePair_signedCircuit C hp, Or.inl hp⟩
  · subst u
    subst z
    have hp : ConsecutivePair p.support d.fst d.snd := by
      obtain ⟨pre, post, heq⟩ := p.mem_darts_iff_fst_snd_infix_support.mp hd
      rw [List.append_assoc] at heq
      exact ⟨pre, post, by simpa only [List.cons_append, List.nil_append] using heq.symm⟩
    exact ⟨agreementDiagonal_symm (agreement_of_consecutivePair_signedCircuit C hp),
      Or.inr hp⟩

private lemma mem_walkEdges_support_getElem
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

private lemma exists_external_segment_of_mem_circuitBoundary
    {G : SimpleGraph Lattice} {r : Lattice}
    {h : Lattice → ℤ} {κ : ℤ} {E : Set (Lattice × Lattice)}
    (p : G.Walk r r) (C : SignedAgreementCircuit h κ p.support)
    (hExternal : ∀ {a b : Lattice}, s(a, b) ∈ p.edges → (a, b) ∈ E)
    {x : ℝ × ℝ} (hx : x ∈ (agreementCircuitPolygon C).boundary) :
    ∃ a b : Lattice, s(a, b) ∈ p.edges ∧ (a, b) ∈ E ∧
      x ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) := by
  obtain ⟨k, hk, hxseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hx
  have hmem := mem_walkEdges_support_getElem p k hk
  exact ⟨p.support[k], p.support[k + 1], hmem, hExternal hmem, hxseg⟩

private lemma exists_component_exterior_sides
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

private lemma exterior_winding_eq_zero {CC : Set (ℝ × ℝ)}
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

private lemma component_winding_eq_of_mem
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
  obtain ⟨q, p, hq, hp, hqedges, hpedges, hcircuit⟩ :=
    exists_root_ordered_planarExternalBoundary_of_isCycles C S he hcyc
  let E := planarExternalBoundaryEdges h
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative))
  have hExternal {a b : Lattice} (heab : s(a, b) ∈ p.edges) : (a, b) ∈ E := by
    exact (hqedges.mp (hpedges.mp heab)).1
  have hpAgreement : (agreementCircuitPolygon hcircuit).boundary ⊆ embeddedAgreementEdges h := by
    intro x hx
    obtain ⟨a, b, _hpab, heab, hxseg⟩ := exists_external_segment_of_mem_circuitBoundary
      p hcircuit hExternal hx
    exact ⟨a, b, heab.1, hxseg⟩
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)
  have hpClosure : (agreementCircuitPolygon hcircuit).boundary ⊆ closure CC := by
    intro x hx
    obtain ⟨a, b, _hpab, heab, hxseg⟩ := exists_external_segment_of_mem_circuitBoundary
      p hcircuit hExternal hx
    exact (heab.2 hxseg).1
  have hinner (v : Lattice) (hv : v ∈ C.1) :
      (agreementCircuitPolygon hcircuit).winding (Pick.toReal v) ≠ 0 := by
    have hrootEdge : s(S.u, S.z) ∈ p.edges := hpedges.mpr (hqedges.mpr
      ⟨he, SimpleGraph.Reachable.refl S.u⟩)
    have hd := circuitDiagonal_of_mem_signedCircuit_edges p hcircuit hrootEdge
    obtain ⟨v₀, w₀, hv₀, hw₀, hdiag, hmid, hsides⟩ := exists_component_exterior_sides C he
    have hne := winding_ne_of_circuitDiagonal hcircuit hd hdiag hv₀ hmid
    have hzero {a : Lattice} (ha : Pick.toReal a ∈ (filledPlanarRegion CC)ᶜ) :
        (agreementCircuitPolygon hcircuit).winding (Pick.toReal a) = 0 :=
      exterior_winding_eq_zero (agreementCircuitPolygon hcircuit) hpClosure ha
    have hvC : v ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    rcases hsides with hs | hs
    · have hv₀C : v₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := component_winding_eq_of_mem
        (agreementCircuitPolygon hcircuit) hpAgreement C.2.2.choose_spec.1 hv₀C hvC
      rw [← hconst]
      have hw₀zero := hzero hs.2.2
      intro hv₀zero
      exact hne (hv₀zero.trans hw₀zero.symm)
    · have hw₀C : w₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := component_winding_eq_of_mem
        (agreementCircuitPolygon hcircuit) hpAgreement C.2.2.choose_spec.1 hw₀C hvC
      rw [← hconst]
      have hv₀zero := hzero hs.2.2
      intro hw₀zero
      exact hne (hv₀zero.trans hw₀zero.symm)
  have hzero {a : Lattice} (ha : Pick.toReal a ∈ (filledPlanarRegion CC)ᶜ) :
      (agreementCircuitPolygon hcircuit).winding (Pick.toReal a) = 0 :=
    exterior_winding_eq_zero (agreementCircuitPolygon hcircuit) hpClosure ha
  have hmem {e : Lattice × Lattice} (hee : e ∈ E) : s(e.1, e.2) ∈ p.edges := by
    obtain ⟨v, w, hv, hw, hdiag, hmid, hsides⟩ := exists_component_exterior_sides C hee
    by_contra hnot
    have hseg : segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆
        (agreementCircuitPolygon hcircuit).boundaryᶜ := by
      intro x hxOdd hxP
      obtain ⟨a, b, hpab, heab, hxEven⟩ := exists_external_segment_of_mem_circuitBoundary
        p hcircuit hExternal hxP
      have hsum : a + b = v + w := even_odd_segment_intersection_eq_midpoint
        heab.1.1 heab.1.2.1 hdiag hv ⟨hxEven, hxOdd⟩
      have hpairs := eq_or_swap_of_diagonal_midpoint heab.1.1 hee.1.1
        heab.1.2.1 hee.1.2.1 (hsum.trans hmid.symm)
      apply hnot
      rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change a = e.1 at h1
        change b = e.2 at h2
        rw [h1, h2] at hpab
        exact hpab
      · change a = e.2 at h1
        change b = e.1 at h2
        rw [h1, h2, Sym2.eq_swap] at hpab
        exact hpab
    have hvw := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon hcircuit)
      hseg (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rcases hsides with hs | hs
    · exact hinner v hs.1 (hvw.trans (hzero hs.2.2))
    · exact hinner w hs.1 (hvw.symm.trans (hzero hs.2.2))
  have hpe : s(u, z) ∈ p.edges := hmem hadj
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
