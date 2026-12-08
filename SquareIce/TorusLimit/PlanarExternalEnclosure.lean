/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.PlanarExternalNoncrossing
import SquareIce.TorusLimit.PlaneAgreementComponents
import SquareIce.TorusLimit.DKKLMIntermediateLevelNesting
import SquareIce.TorusLimit.ActualComponentPotentialValues
import SquareIce.Components.EnclosingCircuitProbability

/-!
# Jordan enclosure by an actual exhaustive exterior circuit

An ordered cycle identified with the literal planar external boundary really
surrounds its bounded odd component. More generally, every face where the
native component potential is nonzero lies in the bounded Jordan side of that
circuit. We identify the filled region and its diameter using the external
boundary.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Metric Filter Topology
namespace SquareIce.TorusLimit.PlanarExternalEnclosure

open InfiniteVolume

private lemma agreement_of_consecutivePair_signedCircuit
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hp : ConsecutivePair γ u z) : AgreementDiagonal h u z := by
  obtain ⟨pre, post, rfl⟩ := hp
  exact (List.isChain_cons_cons.mp C.path.2.right_of_append).1

private lemma circuitDiagonal_of_mem_signedCircuit_edges
    {G : SimpleGraph Lattice} {r : Lattice} {h : Lattice → ℤ} {κ : ℤ}
    (p : G.Walk r r) (C : SignedAgreementCircuit h κ p.support)
    {u z : Lattice} (he : s(u, z) ∈ p.edges) :
    CircuitDiagonal h p.support u z := by
  change s(u, z) ∈ List.map SimpleGraph.Dart.edge p.darts at he
  obtain ⟨d, hd, hed⟩ := List.mem_map.mp he
  rw [SimpleGraph.dart_edge_eq_mk'_iff'] at hed
  rcases hed with ⟨hu, hz⟩ | ⟨hu, hz⟩ <;> subst u <;> subst z
  · have hp : ConsecutivePair p.support d.fst d.snd := by
      obtain ⟨pre, post, heq⟩ := p.mem_darts_iff_fst_snd_infix_support.mp hd
      rw [List.append_assoc] at heq
      exact ⟨pre, post, by simpa only [List.cons_append, List.nil_append] using heq.symm⟩
    exact ⟨agreement_of_consecutivePair_signedCircuit C hp, Or.inl hp⟩
  · have hp : ConsecutivePair p.support d.fst d.snd := by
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
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice} {κ : ℤ}
    (p : (dualBoundaryGraph C.1).Walk r r)
    (cc : SignedAgreementCircuit h κ p.support)
    (hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
    {x : ℝ × ℝ} (hx : x ∈ (agreementCircuitPolygon cc).boundary) :
    ∃ a b : Lattice, s(a, b) ∈ p.edges ∧
      (a, b) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) ∧
      x ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) := by
  obtain ⟨k, hk, hxseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary cc hx
  have hmem := mem_walkEdges_support_getElem p k hk
  exact ⟨p.support[k], p.support[k + 1], hmem, hexternal.mp hmem, hxseg⟩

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
    · exact Or.inl ⟨C.complementComponent_representative ▸ hvC,
        C.complementComponent_representative ▸ hwC, hwU⟩
    · exact Or.inr ⟨C.complementComponent_representative ▸ hwC,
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

/-- Every face of the actual component lies on the bounded Jordan side of its
exhaustive external cycle. -/
theorem mem_interior_of_mem_component
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    {v : Lattice} (hv : v ∈ C.1) :
    Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon cc) := by
  have hrootEdge : s(r, p.snd) ∈ p.edges := p.mk_start_snd_mem_edges hp.not_nil
  have hroot := hexternal.mp hrootEdge
  have hd := circuitDiagonal_of_mem_signedCircuit_edges p cc hrootEdge
  have hpAgreement : (agreementCircuitPolygon cc).boundary ⊆ embeddedAgreementEdges h := by
    intro x hx
    obtain ⟨a, b, _hpab, heab, hxseg⟩ := exists_external_segment_of_mem_circuitBoundary
      C p cc hexternal hx
    exact ⟨a, b, heab.1, hxseg⟩
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)
  have hpClosure : (agreementCircuitPolygon cc).boundary ⊆ closure CC := by
    intro x hx
    obtain ⟨a, b, _hpab, heab, hxseg⟩ := exists_external_segment_of_mem_circuitBoundary
      C p cc hexternal hx
    exact (heab.2 hxseg).1
  have hzero {a : Lattice} (ha : Pick.toReal a ∈ (filledPlanarRegion CC)ᶜ) :
      (agreementCircuitPolygon cc).winding (Pick.toReal a) = 0 :=
    exterior_winding_eq_zero (agreementCircuitPolygon cc) hpClosure ha
  obtain ⟨v₀, w₀, hv₀, hw₀, hdiag, hmid, hsides⟩ :=
    exists_component_exterior_sides C hroot
  have hne := winding_ne_of_circuitDiagonal cc hd hdiag hv₀ hmid
  have hvC : v ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hinner : (agreementCircuitPolygon cc).winding (Pick.toReal v) ≠ 0 := by
    rcases hsides with hs | hs
    · have hv₀C : v₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := component_winding_eq_of_mem
        (agreementCircuitPolygon cc) hpAgreement C.2.2.choose_spec.1 hv₀C hvC
      rw [← hconst]
      exact fun hv₀zero => hne (hv₀zero.trans (hzero hs.2.2).symm)
    · have hw₀C : w₀ ∈ complementComponent h C.representative := by
        rw [C.complementComponent_representative]
        exact hs.1
      have hconst := component_winding_eq_of_mem
        (agreementCircuitPolygon cc) hpAgreement C.2.2.choose_spec.1 hw₀C hvC
      rw [← hconst]
      intro hw₀zero
      exact hne (hzero hs.2.2 |>.trans hw₀zero.symm)
  apply (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon cc)
    (agreementCircuitPolygon_isSimple cc) _).mpr
  refine ⟨?_, hinner⟩
  intro hb
  have hvPlanar : Pick.toReal v ∈ CC :=
    toReal_mem_planarComponent_of_mem_complementComponent C.2.2.choose_spec.1 hvC
  exact (connectedComponentIn_subset _ _ hvPlanar) (hpAgreement hb)

/-- The filled planar component is the union of its literal external
boundary and the bounded side of that boundary. -/
theorem filledPlanarRegion_eq_interior_union_boundary
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support) :
    filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative)) =
      boundedComplementInterior (agreementCircuitPolygon cc) ∪
        (agreementCircuitPolygon cc).boundary := by
  let Cplane := connectedComponentIn (embeddedAgreementEdges h)ᶜ
    (Pick.toReal C.representative)
  let P := agreementCircuitPolygon cc
  have hboundary : P.boundary ⊆ closure Cplane := by
    intro x hx
    obtain ⟨u, z, _, he, hxseg⟩ := exists_external_segment_of_mem_circuitBoundary
      C p cc hexternal hx
    exact (he.2 hxseg).1
  have hrep : C.representative ∈ C.1 := by
    rw [← C.complementComponent_representative]
    exact seed_mem_complementComponent h _
  have hi := mem_interior_of_mem_component C hp hexternal cc hrep
  have hinside : Cplane ⊆ boundedComplementInterior P := by
    intro x hx
    have hx' := planarComponent_subset_of_surroundingAgreementCircuit cc hx
    refine ⟨connectedComponentIn_subset _ _ hx', ?_⟩
    change Bornology.IsBounded (connectedComponentIn (agreementCircuitPolygon cc).boundaryᶜ x)
    rw [← connectedComponentIn_eq hx']
    exact hi.2
  change filledPlanarRegion Cplane = boundedComplementInterior P ∪ P.boundary
  apply Subset.antisymm
  · intro x hx
    by_contra hout
    have hxB : x ∈ P.boundaryᶜ := fun h => hout (Or.inr h)
    let U := connectedComponentIn P.boundaryᶜ x
    have hUnbounded : ¬ Bornology.IsBounded U := fun h => hout (Or.inl ⟨hxB, h⟩)
    have hUopen : IsOpen U := (Pick.boundary_isClosed P).isOpen_compl.connectedComponentIn
    have hdis : Cplane ⊆ Uᶜ := by
      intro y hy hyU
      have hbound := (hinside hy).2
      rw [← connectedComponentIn_eq hyU] at hbound
      exact hUnbounded hbound
    have hUsub : U ⊆ (closure Cplane)ᶜ := by
      intro y hy hcl
      exact (closure_minimal hdis hUopen.isClosed_compl hcl) hy
    change Bornology.IsBounded (connectedComponentIn (closure Cplane)ᶜ x) at hx
    exact hUnbounded (hx.subset (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxB) hUsub))
  · intro x hx
    rcases hx with hi | hb
    · exact hi.2.subset (connectedComponentIn_mono x (compl_subset_compl.mpr hboundary))
    · change Bornology.IsBounded (connectedComponentIn (closure Cplane)ᶜ x)
      rw [connectedComponentIn_eq_empty (by simpa using hboundary hb)]
      exact Bornology.isBounded_empty

/-- An exhaustive external circuit has the same supremum diameter as the
filled planar region of its component. -/
theorem diam_filledPlanarRegion_eq_diam_circuitBoundary
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support) :
    diam (filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal C.representative))) = diam (agreementCircuitPolygon cc).boundary := by
  let P := agreementCircuitPolygon cc
  have hfill : boundedComplementInterior P ∪ P.boundary = filledPlanarRegion P.boundary := by
    ext x
    change (x ∉ P.boundary ∧ Bornology.IsBounded (connectedComponentIn P.boundaryᶜ x)) ∨
      x ∈ P.boundary ↔ Bornology.IsBounded (connectedComponentIn (closure P.boundary)ᶜ x)
    rw [(Pick.boundary_isClosed P).closure_eq]
    by_cases hx : x ∈ P.boundary
    · rw [connectedComponentIn_eq_empty (by simpa using hx)]
      simp [hx, Bornology.isBounded_empty]
    · simp [hx]
  rw [filledPlanarRegion_eq_interior_union_boundary C hp hexternal cc, hfill]
  exact diam_filledPlanarRegion _ (Pick.boundary_isCompact P).isBounded

private lemma adjacent_sides_of_dualBoundaryAdj {F : Set Lattice} {u z : Lattice}
    (hd : dualBoundaryAdj F u z) :
    ∃ v w : Lattice, ((v ∈ F ∧ w ∉ F) ∨ (w ∈ F ∧ v ∉ F)) ∧
      Adjacent u v ∧ Adjacent u w ∧ Adjacent z v ∧ Adjacent z w := by
  obtain ⟨huz, hue, _hz, v, w, hv, hw, hcut, hmid⟩ := hd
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
  refine ⟨v, w, hcut.2, huv, huw, hzv, hzw⟩

/-- The native component potential vanishes at every vertex of a dual
interface cycle whose selected sign is the component's exterior sign. -/
theorem componentPotential_eq_zero_of_mem_support
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    {a : Lattice} (ha : a ∈ p.support) :
    componentPotential h C.representative C.finite_complementComponent_representative a = 0 := by
  rw [p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at ha
  obtain ⟨e, he, hae⟩ := ha
  induction e using Sym2.ind with
  | _ u z =>
    have hae' : Sym2.Mem a s(u, z) := hae
    rw [Sym2.mem_iff'] at hae'
    have hd : dualBoundaryAdj C.1 u z := p.adj_of_mem_edges he
    obtain ⟨v, w, hcut, huv, huw, hzv, hzw⟩ := adjacent_sides_of_dualBoundaryAdj hd
    have hu : u ∈ p.support := p.fst_mem_support_of_mem_edges he
    have hz : z ∈ p.support := p.snd_mem_support_of_mem_edges he
    have hsignu : evenSpin h u = C.potential C.representative :=
      evenSpin_mem_signedAgreementPath cc.path hu
    have hsignz : evenSpin h z = C.potential C.representative :=
      evenSpin_mem_signedAgreementPath cc.path hz
    have endpoint_zero {a : Lattice} (hae : EvenFace a)
        (has : evenSpin h a = C.potential C.representative)
        (hav : Adjacent a v) (haw : Adjacent a w) :
        componentPotential h C.representative
          C.finite_complementComponent_representative a = 0 := by
      have value_of_mem {q : Lattice} (hq : q ∈ C.1) :
          componentPotential h C.representative
              C.finite_complementComponent_representative q =
            C.potential C.representative := by
        apply componentPotential_eq_seed_of_mem_actual
          (componentPotential_gradient h C.representative
            C.finite_complementComponent_representative)
        rwa [C.complementComponent_representative]
      rcases hcut with ⟨hvC, _hwC⟩ | ⟨hwC, _hvC⟩
      · have hg := componentPotential_gradient h C.representative
          C.finite_complementComponent_representative hav
        have hvC' : v ∈ complementComponent h C.representative := by
          rwa [C.complementComponent_representative]
        rw [componentForm_even_mem 1 _ hae hvC', value_of_mem hvC, has] at hg
        simp only [one_mul] at hg
        linarith
      · have hg := componentPotential_gradient h C.representative
          C.finite_complementComponent_representative haw
        have hwC' : w ∈ complementComponent h C.representative := by
          rwa [C.complementComponent_representative]
        rw [componentForm_even_mem 1 _ hae hwC', value_of_mem hwC, has] at hg
        simp only [one_mul] at hg
        linarith
    rcases hae' with rfl | rfl
    · exact endpoint_zero hd.2.1 hsignu huv huw
    · exact endpoint_zero hd.2.2.1 hsignz hzv hzw

private lemma mem_interior_of_zeroConnected
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    {x y : Lattice}
    (hy : Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon cc))
    (hxy : ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) x y)
    (hx : componentPotential h C.representative
      C.finite_complementComponent_representative x ≠ 0) :
    Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon cc) := by
  let χ := componentPotential h C.representative C.finite_complementComponent_representative
  have hxyval : χ x = χ y := eq_of_zeroConnected
    (componentPotential_gradient h C.representative
      C.finite_complementComponent_representative) hxy
  have hyne : χ y ≠ 0 := by rwa [← hxyval]
  have hynot : y ∉ p.support := by
    intro hys
    exact hyne (componentPotential_eq_zero_of_mem_support C hp cc hys)
  have hyx : ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) y x :=
    zeroConnected_symm (componentForm_skew 1 (evenSpin h)
      (complementComponent h C.representative)) hxy
  have hmem : ∀ {a : Lattice}, ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) y a → χ a ≠ 0 ∧ a ∉ p.support := by
    intro a hya
    induction hya with
    | refl => exact ⟨hyne, hynot⟩
    | @tail b c _hbc hstep ih =>
      have hg := componentPotential_gradient h C.representative
        C.finite_complementComponent_representative hstep.1
      rw [hstep.2] at hg
      have hval : χ c = χ b := sub_eq_zero.mp hg
      have hcne : χ c ≠ 0 := by simpa only [hval] using ih.1
      exact ⟨hcne, fun hcs => hcne (componentPotential_eq_zero_of_mem_support C hp cc hcs)⟩
  have hpathAux : ∀ {a : Lattice}, ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) y a →
      Relation.ReflTransGen
        (fun b c : Lattice => Adjacent b c ∧ b ∉ p.support ∧ c ∉ p.support) y a := by
    intro a hya
    induction hya with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hyb hstep ih =>
      exact ih.tail ⟨hstep.1, (hmem hyb).2, (hmem (hyb.tail hstep)).2⟩
  have hpath : Relation.ReflTransGen
      (fun a b : Lattice => Adjacent a b ∧ a ∉ p.support ∧ b ∉ p.support) y x :=
    hpathAux hyx
  exact ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_path
    cc hy {a | a ∉ p.support} (fun _ ha => ha) hpath

/-- The exhaustive external cycle encloses every face at which the actual
component potential is nonzero, not merely the odd component's faces. -/
theorem mem_interior_of_componentPotential_ne_zero
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (hexternal : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    {x : Lattice} (hx : C.potential x ≠ 0) :
    Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon cc) := by
  change componentPotential h C.representative
    C.finite_complementComponent_representative x ≠ 0 at hx
  have hvC {v : Lattice} (hv : v ∈ complementComponent h C.representative) : v ∈ C.1 := by
    rwa [C.complementComponent_representative] at hv
  rcases componentPotential_cover_actual h C.representative
      C.finite_complementComponent_representative x with hzero | ⟨v, hv, hpath⟩ |
    ⟨u, v, _hu, huv, hv, hpath⟩
  · have hval := eq_of_zeroConnected (componentPotential_gradient h C.representative
      C.finite_complementComponent_representative) hzero
    rw [componentPotential_anchor] at hval
    exact (hx hval).elim
  · apply mem_interior_of_zeroConnected C hp cc
      (mem_interior_of_mem_component C hp hexternal cc (hvC hv)) hpath hx
  · have huval : componentPotential h C.representative
        C.finite_complementComponent_representative x =
      componentPotential h C.representative
        C.finite_complementComponent_representative u :=
      eq_of_zeroConnected (componentPotential_gradient h C.representative
        C.finite_complementComponent_representative) hpath
    have hunot : u ∉ p.support := by
      intro hus
      have hzero := componentPotential_eq_zero_of_mem_support C hp cc hus
      rw [huval, hzero] at hx
      exact hx rfl
    have hvin : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon cc) :=
      mem_interior_of_mem_component C hp hexternal cc (hvC hv)
    have huin : Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon cc) :=
      ComponentBandBridge.O1O3ProtectiveBatch.mem_boundedComplementInterior_of_adjacent_of_not_mem
        cc hvin (adjacent_symm huv) hunot
    exact mem_interior_of_zeroConnected C hp cc huin hpath hx


private lemma disjoint_pathTrace_of_opposite_sign
    {h : Lattice → ℤ} {κ τ : ℤ} {γ δ : List Lattice}
    (cc : SignedAgreementCircuit h κ γ) (dd : SignedAgreementCircuit h τ δ)
    (hκ : κ = 1 ∨ κ = -1) (hτ : τ = 1 ∨ τ = -1) (hne : κ ≠ τ) :
    Disjoint (RaySpinka.PlanarDuality.PathTrace γ) (RaySpinka.PlanarDuality.PathTrace δ) := by
  apply Set.disjoint_left.mpr
  intro z hzγ hzδ
  obtain ⟨w, hwγ, hwδ⟩ :=
    PartialCircuitBlocking.exists_common_vertex_of_signedAgreementPath_trace_intersection
      cc.path dd.path ⟨hzγ, hzδ⟩
  rcases hκ with rfl | rfl <;> rcases hτ with rfl | rfl
  · exact (hne rfl).elim
  · exact List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one cc.path dd.path) hwγ hwδ
  · exact List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one dd.path cc.path) hwδ hwγ
  · exact (hne rfl).elim

/-- Active actual exterior circuits with opposite native component signs have
nested bounded Jordan interiors. This is a global circuit-to-parent-order
input; strictness and the same-sign case are deliberately not asserted. -/
theorem interiors_nested_of_active_of_opposite_sign
    {h : Lattice → ℤ} (C D : BoundedOddComponent h) {r s x : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} {q : (dualBoundaryGraph D.1).Walk s s}
    (hp : p.IsCycle) (hq : q.IsCycle)
    (hexp : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)))
    (hexq : ∀ {u z : Lattice}, s(u, z) ∈ q.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal D.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    (dd : SignedAgreementCircuit h (D.potential D.representative) q.support)
    (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0)
    (hsign : C.potential C.representative ≠ D.potential D.representative) :
    boundedComplementInterior (agreementCircuitPolygon cc) ⊆
        boundedComplementInterior (agreementCircuitPolygon dd) ∨
      boundedComplementInterior (agreementCircuitPolygon dd) ⊆
        boundedComplementInterior (agreementCircuitPolygon cc) := by
  have hCsign : C.potential C.representative = 1 ∨ C.potential C.representative = -1 := by
    change componentPotential h C.representative
      C.finite_complementComponent_representative C.representative = 1 ∨
        componentPotential h C.representative
          C.finite_complementComponent_representative C.representative = -1
    exact componentPotential_seed_eq_one_or_neg_one h C.2.2.choose_spec.1
      C.finite_complementComponent_representative
  have hDsign : D.potential D.representative = 1 ∨ D.potential D.representative = -1 := by
    change componentPotential h D.representative
      D.finite_complementComponent_representative D.representative = 1 ∨
        componentPotential h D.representative
          D.finite_complementComponent_representative D.representative = -1
    exact componentPotential_seed_eq_one_or_neg_one h D.2.2.choose_spec.1
      D.finite_complementComponent_representative
  have hdisjoint := disjoint_pathTrace_of_opposite_sign cc dd hCsign hDsign hsign
  exact DKKLMIntermediateLevelGeometry.boundedComplementInterior_nested_of_disjoint
    cc dd hdisjoint
    (mem_interior_of_componentPotential_ne_zero C hp hexp cc hxC)
    (mem_interior_of_componentPotential_ne_zero D hq hexq dd hxD)


private def leftOpenSegment (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (1 - t) • a + t • b) '' Set.Ico 0 1

private lemma isPreconnected_leftOpenSegment (a b : ℝ × ℝ) :
    IsPreconnected (leftOpenSegment a b) := by
  exact (convex_Ico 0 1).isPreconnected.image _ (by fun_prop)

private lemma left_mem_leftOpenSegment (a b : ℝ × ℝ) :
    a ∈ leftOpenSegment a b := by
  refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp

private lemma leftOpenSegment_subset_segment (a b : ℝ × ℝ) :
    leftOpenSegment a b ⊆ segment ℝ a b := by
  rw [segment_eq_image]
  rintro q ⟨t, ht, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

private lemma mem_leftOpenSegment_of_mem_segment_ne {a b q : ℝ × ℝ}
    (hq : q ∈ segment ℝ a b) (hne : q ≠ b) : q ∈ leftOpenSegment a b := by
  rw [segment_eq_image] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
  by_contra hn
  have ht1 : t = 1 := le_antisymm ht.2 (not_lt.mp hn)
  apply hne
  simp [ht1]

private lemma ne_right_of_mem_leftOpenSegment {a b q : ℝ × ℝ}
    (hab : a ≠ b) (hq : q ∈ leftOpenSegment a b) : q ≠ b := by
  obtain ⟨t, ht, rfl⟩ := hq
  intro heq
  change (1 - t) • a + t • b = b at heq
  have hz : (1 - t) • (a - b) = 0 := by
    calc
      (1 - t) • (a - b) = ((1 - t) • a + t • b) - b := by module
      _ = 0 := by rw [heq]; simp
  rcases smul_eq_zero.mp hz with hs | hs
  · linarith [ht.2]
  · exact hab (sub_eq_zero.mp hs)

private lemma midpoint_eq_half (a b : ℝ × ℝ) :
    midpoint ℝ a b = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  rw [midpoint_eq_smul_add]
  norm_num [invOf_eq_inv]

private lemma leftOpenSegment_midpoint_subset_segment (a b : ℝ × ℝ) :
    leftOpenSegment a (midpoint ℝ a b) ⊆ segment ℝ a b := by
  rintro q ⟨t, ht, rfl⟩
  rw [segment_eq_image]
  refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rw [midpoint_eq_half]
  module

private lemma midpoint_toReal_eq_of_diagonal_midpoint {u z v w : Lattice}
    (hmid : u + z = v + w) :
    (1 / 2 : ℝ) • Pick.toReal u + (1 / 2 : ℝ) • Pick.toReal z =
      midpoint ℝ (Pick.toReal v) (Pick.toReal w) := by
  rw [midpoint_eq_half]
  have hx := congrArg Prod.fst hmid
  have hy := congrArg Prod.snd hmid
  simp only [Prod.fst_add, Prod.snd_add] at hx hy
  have hxR := congrArg (fun q : ℤ => (q : ℝ)) hx
  have hyR := congrArg (fun q : ℤ => (q : ℝ)) hy
  push_cast at hxR hyR
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, Pick.toReal] <;> nlinarith

/-- Nested trace-disjoint actual exterior circuits are strictly nested. The
proof uses a component-side half-segment: equality of the interiors would
force the outer circuit's winding to be both nonzero and zero at the midpoint. -/
theorem ssubset_of_exterior_subset_of_disjoint
    {h : Lattice → ℤ} (C D : BoundedOddComponent h) {r s : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} {q : (dualBoundaryGraph D.1).Walk s s}
    (hp : p.IsCycle)
    (hexp : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    (dd : SignedAgreementCircuit h (D.potential D.representative) q.support)
    (hdisjoint : Disjoint (RaySpinka.PlanarDuality.PathTrace p.support)
      (RaySpinka.PlanarDuality.PathTrace q.support))
    (hsubset : boundedComplementInterior (agreementCircuitPolygon cc) ⊆
      boundedComplementInterior (agreementCircuitPolygon dd)) :
    boundedComplementInterior (agreementCircuitPolygon cc) ⊂
      boundedComplementInterior (agreementCircuitPolygon dd) := by
  have hrootEdge : s(r, p.snd) ∈ p.edges := p.mk_start_snd_mem_edges hp.not_nil
  have hroot := hexp.mp hrootEdge
  have hd := circuitDiagonal_of_mem_signedCircuit_edges p cc hrootEdge
  obtain ⟨v₀, w₀, hv₀, hw₀, hdiag, hmid, hsides⟩ :=
    exists_component_exterior_sides C hroot
  have hrootBoundary (a b : Lattice) (hab : ConsecutivePair p.support a b) :
      (1 / 2 : ℝ) • Pick.toReal a + (1 / 2 : ℝ) • Pick.toReal b ∈
        (agreementCircuitPolygon cc).boundary := by
    obtain ⟨e, hae, hbe⟩ := exists_agreementCircuitPolygon_edge_of_consecutivePair cc hab
    rw [Pick.LatticePolygon.boundary]
    refine Set.mem_iUnion.mpr ⟨e, ?_⟩
    change (1 / 2 : ℝ) • Pick.toReal a + (1 / 2 : ℝ) • Pick.toReal b ∈ segment ℝ
      (Pick.toReal ((agreementCircuitPolygon cc).vert e))
      (Pick.toReal ((agreementCircuitPolygon cc).vert
        (e + (1 : ZMod p.support.dropLast.length))))
    rw [hae, hbe, segment_eq_image]
    exact ⟨1 / 2, by norm_num, by module⟩
  have side_contradiction {a b : Lattice} (haC : a ∈ C.1) (haodd : OddFace a)
      (hdiagonal : DiagonalAdjacent a b) (hmid' : r + p.snd = a + b)
      (heq : boundedComplementInterior (agreementCircuitPolygon cc) =
        boundedComplementInterior (agreementCircuitPolygon dd)) : False := by
    let M := midpoint ℝ (Pick.toReal a) (Pick.toReal b)
    have haInsideC := mem_interior_of_mem_component C hp hexp cc haC
    have haInsideD := hsubset haInsideC
    have haDne := ((mem_boundedComplementInterior_iff_winding
      (agreementCircuitPolygon dd) (agreementCircuitPolygon_isSimple dd) _).mp haInsideD).2
    have hmBoundary : M ∈ (agreementCircuitPolygon cc).boundary := by
      have hmRoot := midpoint_toReal_eq_of_diagonal_midpoint hmid'
      show midpoint ℝ (Pick.toReal a) (Pick.toReal b) ∈
        (agreementCircuitPolygon cc).boundary
      rw [← hmRoot]
      rcases hd.2 with hc | hc
      · exact hrootBoundary r p.snd hc
      · simpa only [add_comm] using hrootBoundary p.snd r hc
    have hmPathC : M ∈ RaySpinka.PlanarDuality.PathTrace p.support :=
      PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace cc hmBoundary
    have hmNotPathD : M ∉ RaySpinka.PlanarDuality.PathTrace q.support := by
      intro hmD
      exact Set.disjoint_left.mp hdisjoint hmPathC hmD
    have hmOffD : M ∉ (agreementCircuitPolygon dd).boundary := by
      intro hmD
      exact hmNotPathD
        (PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace dd hmD)
    have hmNotIntD : M ∉ boundedComplementInterior (agreementCircuitPolygon dd) := by
      rw [← heq]
      exact fun hmC => hmC.1 hmBoundary
    have hmDzero : (agreementCircuitPolygon dd).winding M = 0 := by
      by_contra hn
      exact hmNotIntD ((mem_boundedComplementInterior_iff_winding
        (agreementCircuitPolygon dd) (agreementCircuitPolygon_isSimple dd) _).mpr ⟨hmOffD, hn⟩)
    have hoffC : leftOpenSegment (Pick.toReal a) M ⊆
        (agreementCircuitPolygon cc).boundaryᶜ := by
      intro z hz hzC
      have hzOdd : z ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) :=
        leftOpenSegment_midpoint_subset_segment _ _ hz
      obtain ⟨k, hk, hzEven⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary cc hzC
      have hagree : AgreementDiagonal h p.support[k] p.support[k + 1] :=
        List.isChain_iff_getElem.mp cc.path.2 k hk
      have hzMid := eq_real_midpoint_of_even_odd_segment_intersection
        hagree.1 hagree.2.1 hdiagonal haodd ⟨hzEven, hzOdd⟩
      have hsum : p.support[k] + p.support[k + 1] = a + b :=
        even_odd_segment_intersection_eq_midpoint
          hagree.1 hagree.2.1 hdiagonal haodd ⟨hzEven, hzOdd⟩
      have heqMid : z = M := hzMid.trans (midpoint_toReal_eq_of_diagonal_midpoint hsum)
      exact (ne_right_of_mem_leftOpenSegment
        (by
          intro haM
          have habR : Pick.toReal a = Pick.toReal b :=
            (midpoint_eq_left_iff ℝ (x := Pick.toReal a) (y := Pick.toReal b)).mp haM.symm
          have hab : a = b :=
            (Real.isometry_intCast.prodMap Real.isometry_intCast).injective habR
          subst b
          have := hdiagonal
          rw [diagonalAdjacent_iff_coords] at this
          omega) hz) heqMid
    have hinsideOpen : leftOpenSegment (Pick.toReal a) M ⊆
        boundedComplementInterior (agreementCircuitPolygon cc) := by
      intro z hz
      apply (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon cc)
        (agreementCircuitPolygon_isSimple cc) _).mpr
      refine ⟨hoffC hz, ?_⟩
      have hconst := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon cc)
        hoffC (isPreconnected_leftOpenSegment _ _)
        (left_mem_leftOpenSegment _ _) hz
      rw [← hconst]
      exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon cc)
        (agreementCircuitPolygon_isSimple cc) _).mp haInsideC).2
    have hoffD : segment ℝ (Pick.toReal a) M ⊆
        (agreementCircuitPolygon dd).boundaryᶜ := by
      intro z hz
      by_cases hzM : z = M
      · simpa [hzM] using hmOffD
      · have hzOpen := mem_leftOpenSegment_of_mem_segment_ne hz hzM
        have hzD : z ∈ boundedComplementInterior (agreementCircuitPolygon dd) := by
          rw [← heq]
          exact hinsideOpen hzOpen
        exact hzD.1
    have hconstD := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon dd)
      hoffD (convex_segment _ _).isPreconnected
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    exact haDne (hconstD.trans hmDzero)
  refine ⟨hsubset, ?_⟩
  intro heq
  rcases hsides with hs | hs
  · exact side_contradiction hs.1 hv₀ hdiag hmid (Set.Subset.antisymm hsubset heq)
  · exact side_contradiction hs.1 hw₀ (diagonalAdjacent_symm hdiag)
      (by simpa only [add_comm] using hmid) (Set.Subset.antisymm hsubset heq)

/-- Active actual exterior circuits with opposite native signs are strictly
nested in one direction. No separate strict-nesting premise is retained. -/
theorem interiors_ssubset_of_active_of_opposite_sign
    {h : Lattice → ℤ} (C D : BoundedOddComponent h) {r s x : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} {q : (dualBoundaryGraph D.1).Walk s s}
    (hp : p.IsCycle) (hq : q.IsCycle)
    (hexp : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)))
    (hexq : ∀ {u z : Lattice}, s(u, z) ∈ q.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal D.representative)))
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    (dd : SignedAgreementCircuit h (D.potential D.representative) q.support)
    (hxC : C.potential x ≠ 0) (hxD : D.potential x ≠ 0)
    (hsign : C.potential C.representative ≠ D.potential D.representative) :
    boundedComplementInterior (agreementCircuitPolygon cc) ⊂
        boundedComplementInterior (agreementCircuitPolygon dd) ∨
      boundedComplementInterior (agreementCircuitPolygon dd) ⊂
        boundedComplementInterior (agreementCircuitPolygon cc) := by
  have hCsign : C.potential C.representative = 1 ∨ C.potential C.representative = -1 := by
    change componentPotential h C.representative
      C.finite_complementComponent_representative C.representative = 1 ∨
        componentPotential h C.representative
          C.finite_complementComponent_representative C.representative = -1
    exact componentPotential_seed_eq_one_or_neg_one h C.2.2.choose_spec.1
      C.finite_complementComponent_representative
  have hDsign : D.potential D.representative = 1 ∨ D.potential D.representative = -1 := by
    change componentPotential h D.representative
      D.finite_complementComponent_representative D.representative = 1 ∨
        componentPotential h D.representative
          D.finite_complementComponent_representative D.representative = -1
    exact componentPotential_seed_eq_one_or_neg_one h D.2.2.choose_spec.1
      D.finite_complementComponent_representative
  have hdisjoint := disjoint_pathTrace_of_opposite_sign cc dd hCsign hDsign hsign
  rcases interiors_nested_of_active_of_opposite_sign C D hp hq hexp hexq cc dd
    hxC hxD hsign with hsub | hsub
  · exact Or.inl (ssubset_of_exterior_subset_of_disjoint C D hp hexp cc dd hdisjoint hsub)
  · exact Or.inr (ssubset_of_exterior_subset_of_disjoint D C hq hexq dd cc hdisjoint.symm hsub)

end SquareIce.TorusLimit.PlanarExternalEnclosure
