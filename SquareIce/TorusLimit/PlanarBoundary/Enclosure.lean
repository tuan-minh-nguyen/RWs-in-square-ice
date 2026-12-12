/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.PlanarBoundary.Noncrossing
import SquareIce.TorusLimit.PlaneAgreementComponents
import SquareIce.DKKLM.Circuit.IntermediateLevelNesting
import SquareIce.TorusLimit.PartialCircuitBlocking

/-!
# The region enclosed by an exterior circuit

We prove that the bounded component and every face with nonzero component
potential lie in the interior of the exterior circuit. We identify the
filled region and compute its diameter from the circuit.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Metric Filter Topology
namespace SquareIce.TorusLimit.PlanarExternalEnclosure

open InfiniteVolume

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
  have hinner := winding_ne_zero_of_mem_component C p cc hroot hrootEdge hv
  have hpAgreement := (boundary_subset_of_dualBoundaryWalk C p cc).1
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)
  have hvC : v ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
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
  have hboundary : P.boundary ⊆ closure Cplane := (boundary_subset_of_dualBoundaryWalk C p cc).2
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

/-- The native component potential vanishes at every vertex of a dual
interface cycle whose selected sign is the component's exterior sign. -/
theorem componentPotential_eq_zero_of_mem_support
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {r : Lattice}
    {p : (dualBoundaryGraph C.1).Walk r r} (hp : p.IsCycle)
    (cc : SignedAgreementCircuit h (C.potential C.representative) p.support)
    {a : Lattice} (ha : a ∈ p.support) :
    componentPotential h C.representative C.finite_complementComponent_representative a = 0 := by
  have hae := evenFace_mem_signedAgreementPath cc.path ha
  have has := evenSpin_mem_signedAgreementPath cc.path ha
  obtain ⟨v, hv, hav⟩ : ∃ v ∈ C.1, Adjacent a v := by
    rw [p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at ha
    obtain ⟨e, he, ha'⟩ := ha
    induction e using Sym2.ind with
    | _ u z =>
      have hmem : Sym2.Mem a s(u, z) := ha'
      rw [Sym2.mem_iff'] at hmem
      have hd : dualBoundaryAdj C.1 u z := p.adj_of_mem_edges he
      obtain ⟨v, hv, _, huv, hzv⟩ := exists_common_neighbor_of_dualBoundaryAdj hd
      rcases hmem with rfl | rfl
      · exact ⟨v, hv, huv⟩
      · exact ⟨v, hv, hzv⟩
  have hvC : v ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hval : componentPotential h C.representative
      C.finite_complementComponent_representative v = C.potential C.representative :=
    componentPotential_eq_seed_of_mem_actual
      (componentPotential_gradient h C.representative C.finite_complementComponent_representative)
      hvC
  have hg := componentPotential_gradient h C.representative
    C.finite_complementComponent_representative hav
  rw [componentForm_even_mem 1 _ hae hvC, hval, has] at hg
  simp only [one_mul] at hg
  linarith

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
  obtain ⟨v₀, w₀, hv₀, hdiag, hmid, hvC, _⟩ :=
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
  exact side_contradiction hvC hv₀ hdiag hmid (Set.Subset.antisymm hsubset heq)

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
