import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalization
import SquareIce.Probability.RaySpinkaPlanarDualityM2

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical

namespace SquareIce.Analysis.O2NativeCelwideTwoCircuit

open SquareIce Components InfiniteVolume TorusLimit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

private theorem potential_representative_eq_one_or_neg_one {h : Lattice → ℤ}
    (C : BoundedOddComponent h) :
    C.potential C.representative = 1 ∨ C.potential C.representative = -1 := by
  simpa only [BoundedOddComponent.potential, BoundedOddComponent.representative] using
    (componentPotential_seed_eq_one_or_neg_one h C.2.2.choose_spec.1
      C.finite_complementComponent_representative)

private theorem potential_representative_ne_zero {h : Lattice → ℤ}
    (C : BoundedOddComponent h) : C.potential C.representative ≠ 0 := by
  rcases potential_representative_eq_one_or_neg_one C with hc | hc <;> rw [hc] <;> norm_num

private theorem potential_eq_two_mul_representative_of_even_of_ne_zero
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {z : Lattice}
    (hz : EvenFace z) (hne : C.potential z ≠ 0) :
    C.potential z = 2 * C.potential C.representative := by
  have hzC : z ∉ complementComponent h C.representative := by
    intro hzmem
    have hzodd := oddFace_of_mem_complementComponent C.2.2.choose_spec.1 hzmem
    exact not_evenFace_of_oddFace hzodd hz
  have heven : Even (C.potential z) := by
    change Even (componentPotential h C.representative
      C.finite_complementComponent_representative z)
    exact even_componentPotential_of_not_mem h C.2.2.choose_spec.1
      C.finite_complementComponent_representative hzC
  have hvalues : C.potential z = 0 ∨ C.potential z = C.potential C.representative ∨
      C.potential z = 2 * C.potential C.representative := by
    simpa only [BoundedOddComponent.potential, BoundedOddComponent.representative] using
      (componentPotential_values_up_to_sign h C.2.2.choose_spec.1
        C.finite_complementComponent_representative z)
  rcases hvalues with hz0 | hz1 | hz2
  · exact (hne hz0).elim
  · exfalso
    rcases potential_representative_eq_one_or_neg_one C with hc | hc <;>
      rw [hz1, hc] at heven <;> norm_num at heven
  · exact hz2

private theorem potential_mem_eq_representative {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {q : Lattice} (hq : q ∈ C.1) :
    C.potential q = C.potential C.representative := by
  change componentPotential h C.representative C.finite_complementComponent_representative q = _
  apply componentPotential_eq_seed_of_mem_actual
    (componentPotential_gradient h C.representative C.finite_complementComponent_representative)
  rwa [C.complementComponent_representative]

private theorem potential_ne_zero_of_adjacent_of_two_mul {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {a q : Lattice} (ha : EvenFace a)
    (haq : Adjacent a q) (hval : C.potential a = 2 * C.potential C.representative) :
    C.potential q ≠ 0 := by
  by_cases hq : q ∈ C.1
  · rw [potential_mem_eq_representative C hq]
    exact potential_representative_ne_zero C
  · have hq' : q ∉ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    have hg := componentPotential_gradient h C.representative
      C.finite_complementComponent_representative haq
    rw [componentForm_even_not_mem 1 _ ha hq'] at hg
    change C.potential q - C.potential a = 0 at hg
    rw [hval] at hg
    have hc := potential_representative_ne_zero C
    change C.potential q ≠ 0
    omega

private theorem potential_two_mul_of_agreementDiagonal {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {a b : Lattice} (hab : AgreementDiagonal h a b)
    (ha : C.potential a = 2 * C.potential C.representative) :
    C.potential b = 2 * C.potential C.representative := by
  obtain ⟨q, w, hq, hw, hqw, hmid, haq, haw, hbq, hbw⟩ :=
    exists_oddSideCells_of_diagonalAdjacent hab.1 hab.2.1
  have hb : EvenFace b := evenFace_of_diagonal hab.1 hab.2.1
  apply potential_eq_two_mul_representative_of_even_of_ne_zero C hb
  by_cases hqC : q ∈ C.1
  · have hqval : C.potential q = C.potential C.representative :=
      potential_mem_eq_representative C hqC
    intro hb0
    have hg := componentPotential_gradient h C.representative
      C.finite_complementComponent_representative hbq
    have hqC' : q ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    rw [componentForm_even_mem 1 _ hb hqC'] at hg
    change C.potential q - C.potential b = 1 * evenSpin h b at hg
    rw [hqval] at hg
    simp only [one_mul] at hg
    rw [hb0] at hg
    have hga := componentPotential_gradient h C.representative
      C.finite_complementComponent_representative haq
    rw [componentForm_even_mem 1 _ hab.2.1 hqC'] at hga
    change C.potential q - C.potential a = 1 * evenSpin h a at hga
    rw [hqval, ha] at hga
    simp only [one_mul] at hga
    rw [← hab.2.2] at hg
    have hc := potential_representative_ne_zero C
    omega
  · have hqC' : q ∉ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    have hgb := componentPotential_gradient h C.representative
      C.finite_complementComponent_representative hbq
    rw [componentForm_even_not_mem 1 _ hb hqC'] at hgb
    change C.potential q - C.potential b = 0 at hgb
    intro hb0
    exact (potential_ne_zero_of_adjacent_of_two_mul C hab.2.1 haq ha) (show C.potential q = 0 by omega)

private theorem potential_two_mul_of_agreementDiagonal_symm {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {a b : Lattice} (hab : AgreementDiagonal h a b)
    (hb : C.potential b = 2 * C.potential C.representative) :
    C.potential a = 2 * C.potential C.representative :=
  potential_two_mul_of_agreementDiagonal C (agreementDiagonal_symm hab) hb

/-- One nonzero potential on a signed circuit has the same value `2c` at every
vertex of that circuit.  The circuit itself supplies the discrete chain. -/
theorem potential_eq_two_mul_representative_of_mem_signedCircuit {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ) {a z : Lattice} (ha : a ∈ δ)
    (hval : C.potential a = 2 * C.potential C.representative) (hz : z ∈ δ) :
    C.potential z = 2 * C.potential C.representative := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp ha
  have hchain := D.path.2
  have hright : List.IsChain (AgreementDiagonal h) (a :: post) := by
    exact hchain.right_of_append
  have hleft : List.IsChain (AgreementDiagonal h) (pre ++ [a]) := by
    have hc : List.IsChain (AgreementDiagonal h) ((pre ++ [a]) ++ post) := by
      simpa only [List.append_assoc, List.singleton_append] using hchain
    exact hc.left_of_append
  rcases List.mem_append.mp hz with hzpre | hzpost
  · exact hleft.backwards_concat_induction
      (fun x => C.potential x = 2 * C.potential C.representative) pre
      (fun {_ _} hxy hy => potential_two_mul_of_agreementDiagonal_symm C hxy hy) hval z hzpre
  · rcases List.mem_cons.mp hzpost with rfl | hztail
    · exact hval
    · exact hright.cons_induction
        (fun x => C.potential x = 2 * C.potential C.representative) post
        (fun {_ _} hxy hx => potential_two_mul_of_agreementDiagonal C hxy hx) hval z hztail

private theorem disjoint_pathTrace_exterior_of_two_mul {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (E : NativeExteriorEnclosure C)
    {κ : ℤ} {δ : List Lattice} (D : SignedAgreementCircuit h κ δ)
    (hval : ∀ z ∈ δ, C.potential z = 2 * C.potential C.representative) :
    Disjoint (RaySpinka.PlanarDuality.PathTrace E.walk.support)
      (RaySpinka.PlanarDuality.PathTrace δ) := by
  apply Set.disjoint_left.mpr
  intro x hxE hxD
  obtain ⟨z, hzE, hzD⟩ :=
    PartialCircuitBlocking.exists_common_vertex_of_signedAgreementPath_trace_intersection
      E.signedCircuit.path D.path ⟨hxE, hxD⟩
  have he := E.potential_eq_zero_of_mem_walk_support hzE
  have hd := hval z hzD
  have hc := potential_representative_ne_zero C
  omega

/-- A signed circuit on which a component has the nonzero even potential lies
on the bounded Jordan side of the component's exhaustive exterior cycle. -/
theorem boundedInterior_subset_exterior_of_mem_of_two_mul {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (E : NativeExteriorEnclosure C)
    {κ : ℤ} {δ : List Lattice} (D : SignedAgreementCircuit h κ δ)
    {a : Lattice} (ha : a ∈ δ)
    (hval : C.potential a = 2 * C.potential C.representative) :
    boundedComplementInterior (agreementCircuitPolygon D) ⊆
      boundedComplementInterior (agreementCircuitPolygon E.signedCircuit) := by
  have hall : ∀ z ∈ δ, C.potential z = 2 * C.potential C.representative :=
    fun z hz => potential_eq_two_mul_representative_of_mem_signedCircuit C D ha hval hz
  have hdisjoint := disjoint_pathTrace_exterior_of_two_mul C E D hall
  obtain ⟨u, z, hd, hau⟩ := exists_circuitDiagonal_of_mem D ha
  obtain ⟨q, w, hq, hw, hqw, hmid, huq, huw, hzq, hzw, hsep⟩ :=
    oddSideCells_jordan_separated D hd
  have hzEven : EvenFace z := evenFace_of_diagonal hd.1.1 hd.1.2.1
  have hqne : C.potential q ≠ 0 := by
    rcases hau with rfl | rfl
    · exact potential_ne_zero_of_adjacent_of_two_mul C hd.1.2.1 huq hval
    · exact potential_ne_zero_of_adjacent_of_two_mul C hzEven hzq hval
  have hwne : C.potential w ≠ 0 := by
    rcases hau with rfl | rfl
    · exact potential_ne_zero_of_adjacent_of_two_mul C hd.1.2.1 huw hval
    · exact potential_ne_zero_of_adjacent_of_two_mul C hzEven hzw hval
  have hqE := E.mem_interior_of_potential_ne_zero hqne
  have hwE := E.mem_interior_of_potential_ne_zero hwne
  rcases hsep with hsep | hsep
  · rcases DKKLMIntermediateLevelGeometry.boundedComplementInterior_nested_of_disjoint
      D E.signedCircuit hdisjoint.symm hsep.1 hqE with hDE | hED
    · exact hDE
    · exact (hsep.2 (hED hwE)).elim
  · rcases DKKLMIntermediateLevelGeometry.boundedComplementInterior_nested_of_disjoint
      D E.signedCircuit hdisjoint.symm hsep.1 hwE with hDE | hED
    · exact hDE
    · exact (hsep.2 (hED hqE)).elim

private theorem walk_mem_edges_support_getElem {G : SimpleGraph Lattice}
    {r : Lattice} (p : G.Walk r r) (k : ℕ) (hk : k + 1 < p.support.length) :
    s(p.support[k], p.support[k + 1]) ∈ p.edges := by
  have hklen : k < p.length := by
    rw [SimpleGraph.Walk.length_support] at hk
    omega
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  refine ⟨k, hklen, ?_⟩
  rw [p.getVert_eq_support_getElem hklen.le,
    p.getVert_eq_support_getElem (by omega : k + 1 ≤ p.length)]

private theorem external_boundary_subset_closure_component {h : Lattice → ℤ}
    (C : BoundedOddComponent h) (E : NativeExteriorEnclosure C) :
    (agreementCircuitPolygon E.signedCircuit).boundary ⊆ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)) := by
  intro x hx
  obtain ⟨k, hk, hxseg⟩ :=
    exists_original_edge_of_mem_agreementCircuitPolygon_boundary E.signedCircuit hx
  have he := E.externalEdges.mp (walk_mem_edges_support_getElem E.walk k hk)
  exact (he.2 hxseg).1

private theorem mem_enclosingInterior_of_mem_exterior_support_of_two_mul
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (E : NativeExteriorEnclosure C)
    {κ : ℤ} {δ : List Lattice} (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∈
      boundedComplementInterior (agreementCircuitPolygon D))
    (hval : ∀ z ∈ δ, C.potential z = 2 * C.potential C.representative)
    {z : Lattice} (hz : z ∈ E.walk.support) :
    Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon D) := by
  let CC := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)
  let U := connectedComponentIn (agreementCircuitPolygon D).boundaryᶜ
    (Pick.toReal C.representative)
  have hCC : CC ⊆ U := planarComponent_subset_of_surroundingAgreementCircuit D
  have hUb : Bornology.IsBounded U := hrep.2
  have hdisjoint := disjoint_pathTrace_exterior_of_two_mul C E D hval
  have hzEboundary : Pick.toReal z ∈ (agreementCircuitPolygon E.signedCircuit).boundary :=
    TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem
      E.signedCircuit hz
  have hzclosureCC : Pick.toReal z ∈ closure CC :=
    external_boundary_subset_closure_component C E hzEboundary
  have hzclosureU : Pick.toReal z ∈ closure U := closure_mono hCC hzclosureCC
  have hzDb : Pick.toReal z ∉ (agreementCircuitPolygon D).boundary := by
    intro hzb
    exact Set.disjoint_left.mp hdisjoint
      (PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace
        E.signedCircuit hzEboundary)
      (PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace D hzb)
  by_contra hzD
  let V := connectedComponentIn (agreementCircuitPolygon D).boundaryᶜ (Pick.toReal z)
  have hzV : Pick.toReal z ∈ V := mem_connectedComponentIn hzDb
  have hVopen : IsOpen V :=
    (Pick.boundary_isClosed _).isOpen_compl.connectedComponentIn
  have hVb : ¬ Bornology.IsBounded V := by
    intro hb
    exact hzD ⟨hzDb, hb⟩
  obtain ⟨x, hxV, hxU⟩ := (mem_closure_iff.mp hzclosureU) V hVopen hzV
  have hUV : U = V :=
    (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hxV).symm
  exact hVb (hUV ▸ hUb)

/-- Every enclosing signed agreement circuit has zero native component
potential.  No discrete face-connectivity or radius-shell premise is used. -/
theorem potential_eq_zero_of_mem_signedCircuit_of_representative_mem_interior
    {h : Lattice → ℤ} (C : BoundedOddComponent h) (E : NativeExteriorEnclosure C)
    {κ : ℤ} {δ : List Lattice} (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∈
      boundedComplementInterior (agreementCircuitPolygon D))
    {z : Lattice} (hz : z ∈ δ) : C.potential z = 0 := by
  by_contra hne
  have hzEven : EvenFace z := (List.forall_iff_forall_mem.mp D.path.1 z hz).1
  have hval := potential_eq_two_mul_representative_of_even_of_ne_zero C hzEven hne
  have hall : ∀ x ∈ δ, C.potential x = 2 * C.potential C.representative :=
    fun x hx => potential_eq_two_mul_representative_of_mem_signedCircuit C D hz hval hx
  have hDE := boundedInterior_subset_exterior_of_mem_of_two_mul C E D hz hval
  have hroot := E.walk.start_mem_support
  have hrootD := mem_enclosingInterior_of_mem_exterior_support_of_two_mul
    C E D hrep hall hroot
  have hrootE := hDE hrootD
  exact hrootE.1
    (TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem
      E.signedCircuit hroot)

private theorem odd_not_mem_component_of_inside_or_mem_circuit_of_representative_not_mem
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon D))
    {x : Lattice} (hxodd : OddFace x)
    (hx : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon D) ∨ x ∈ δ) :
    x ∉ C.1 := by
  intro hxC
  have hxInside : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon D) := by
    rcases hx with hx | hx
    · exact hx
    · exact (not_evenFace_of_oddFace hxodd
        ((List.forall_iff_forall_mem.mp D.path.1 x hx).1)).elim
  have hrepOff : Pick.toReal C.representative ∉ (agreementCircuitPolygon D).boundary :=
    toReal_oddFace_not_mem_agreementCircuitPolygon_boundary D C.2.2.choose_spec.1
  have hrepW : (agreementCircuitPolygon D).winding (Pick.toReal C.representative) = 0 := by
    by_contra hn
    exact hrep ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon D)
      (agreementCircuitPolygon_isSimple D) _).mpr ⟨hrepOff, hn⟩)
  have hxW : (agreementCircuitPolygon D).winding (Pick.toReal x) ≠ 0 :=
    ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon D)
      (agreementCircuitPolygon_isSimple D) _).mp hxInside).2
  have hxC' : x ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hxCC := toReal_mem_planarComponent_of_mem_complementComponent
    C.2.2.choose_spec.1 hxC'
  have hrepCC : Pick.toReal C.representative ∈ connectedComponentIn
      (agreementCircuitPolygon D).boundaryᶜ (Pick.toReal C.representative) :=
    mem_connectedComponentIn hrepOff
  have hxCircuitCC := planarComponent_subset_of_surroundingAgreementCircuit D hxCC
  have hconst := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon D)
    (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn hrepCC hxCircuitCC
  exact hxW (hconst.symm.trans hrepW)

private theorem zeroStep_of_outside_enclosing_circuit {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon D))
    {x y : Lattice} (hxy : Adjacent x y)
    (hx : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon D) ∨ x ∈ δ)
    (hy : Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon D) ∨ y ∈ δ) :
    ZeroStep (componentForm 1 (evenSpin h) (complementComponent h C.representative)) x y := by
  have hnot (a : Lattice) (haodd : OddFace a)
      (ha : Pick.toReal a ∈ boundedComplementInterior (agreementCircuitPolygon D) ∨ a ∈ δ) :
      a ∉ complementComponent h C.representative := by
    have haC := odd_not_mem_component_of_inside_or_mem_circuit_of_representative_not_mem
      C D hrep haodd ha
    rwa [C.complementComponent_representative]
  refine ⟨hxy, ?_⟩
  rcases evenFace_or_oddFace x with hxe | hxo
  · have hyo := oddFace_of_even_adjacent hxy hxe
    have hyC := hnot y hyo hy
    simp [componentForm, hxe, hyC]
  · have hxC := hnot x hxo hx
    have hxe : ¬ EvenFace x := not_evenFace_of_oddFace hxo
    simp [componentForm, hxe, hxC]

private theorem zeroConnected_or_mem_interior_of_representative_not_mem_interior
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon D))
    {x u : Lattice} (hx : Pick.toReal x ∈
      boundedComplementInterior (agreementCircuitPolygon D))
    (hp : Relation.ReflTransGen Adjacent x u) :
    (∃ z ∈ δ, ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) x z) ∨
    (ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) x u ∧
      Pick.toReal u ∈ boundedComplementInterior (agreementCircuitPolygon D)) := by
  induction hp with
  | refl => exact Or.inr ⟨Relation.ReflTransGen.refl, hx⟩
  | @tail v w hvw hstep ih =>
    rcases ih with ⟨z, hz, hzx⟩ | ⟨hxv, hv⟩
    · exact Or.inl ⟨z, hz, hzx⟩
    · by_cases hw : w ∈ δ
      · exact Or.inl ⟨w, hw, hxv.tail
          (zeroStep_of_outside_enclosing_circuit C D hrep hstep (Or.inl hv) (Or.inr hw))⟩
      · by_cases hwInt : Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon D)
        · exact Or.inr ⟨hxv.tail
            (zeroStep_of_outside_enclosing_circuit C D hrep hstep (Or.inl hv) (Or.inl hwInt)),
            hwInt⟩
        · exact (hw (TorusLimit.DKKLMAuxiliary.mem_circuit_of_adjacent_inside_outside D
            hstep hv hwInt)).elim

/-- If the representative is outside a signed circuit, an arbitrary ordinary
face path from its bounded interior to the circuit reaches a circuit vertex by
zero-form steps. -/
theorem exists_zeroConnected_to_signedCircuit_of_representative_not_mem_interior
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon D))
    {x u : Lattice} (hx : Pick.toReal x ∈
      boundedComplementInterior (agreementCircuitPolygon D)) (hu : u ∈ δ)
    (hp : Relation.ReflTransGen Adjacent x u) :
    ∃ z ∈ δ, ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h C.representative)) x z := by
  rcases zeroConnected_or_mem_interior_of_representative_not_mem_interior
    C D hrep hx hp with hz | ⟨_, huInt⟩
  · exact hz
  · exact (huInt.1
      (TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem D hu)).elim

private theorem potential_eq_zero_of_mem_signedCircuit_of_mem_eq_zero {h : Lattice → ℤ}
    (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ) {a z : Lattice} (ha : a ∈ δ)
    (hzero : C.potential a = 0) (hz : z ∈ δ) : C.potential z = 0 := by
  by_contra hne
  have hzEven : EvenFace z := (List.forall_iff_forall_mem.mp D.path.1 z hz).1
  have hval := potential_eq_two_mul_representative_of_even_of_ne_zero C hzEven hne
  have hall := potential_eq_two_mul_representative_of_mem_signedCircuit C D hz hval ha
  have hc := potential_representative_ne_zero C
  omega

/-- Potential is constant on the bounded side of a signed circuit whenever the
actual component representative is outside that circuit.  The proof uses a
first circuit hit of an arbitrary ordinary face path, not an interior
connectivity hypothesis. -/
theorem potential_eq_of_mem_signedCircuit_of_representative_not_mem_interior
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon D))
    {x u : Lattice} (hx : Pick.toReal x ∈
      boundedComplementInterior (agreementCircuitPolygon D)) (hu : u ∈ δ) :
    C.potential x = C.potential u := by
  obtain ⟨z, hz, hpath⟩ := exists_zeroConnected_to_signedCircuit_of_representative_not_mem_interior
    C D hrep hx hu (facePath_to_actual x u)
  have heq := eq_of_zeroConnected
    (componentPotential_gradient h C.representative C.finite_complementComponent_representative)
    hpath
  change C.potential x = C.potential z at heq
  by_cases hu0 : C.potential u = 0
  · have hz0 := potential_eq_zero_of_mem_signedCircuit_of_mem_eq_zero C D hu hu0 hz
    exact heq.trans (hz0.trans hu0.symm)
  · have huEven : EvenFace u := (List.forall_iff_forall_mem.mp D.path.1 u hu).1
    have huval := potential_eq_two_mul_representative_of_even_of_ne_zero C huEven hu0
    have hzval := potential_eq_two_mul_representative_of_mem_signedCircuit C D hu huval hz
    exact heq.trans (hzval.trans huval.symm)

private theorem rtc_with_mem_of_nat_chain (P : Lattice → Prop) (f : ℕ → Lattice)
    (N : ℕ) (hadj : ∀ n < N, Adjacent (f n) (f (n + 1)))
    (hmem : ∀ n ≤ N, P (f n)) :
    Relation.ReflTransGen (fun u v => Adjacent u v ∧ P u ∧ P v) (f 0) (f N) := by
  induction N with
  | zero => exact Relation.ReflTransGen.refl
  | succ N ih =>
    have hprev : Relation.ReflTransGen (fun u v => Adjacent u v ∧ P u ∧ P v)
        (f 0) (f N) := by
      apply ih (fun n hn => hadj n (by omega)) (fun n hn => hmem n (by omega))
    exact hprev.tail ⟨hadj N (by omega), hmem N (by omega), hmem (N + 1) (by omega)⟩

private theorem box_path_x (a : Lattice) {q : ℕ} {x y t : ℤ}
    (hstart : (x, t) ∈ centeredFaceBox a q) (hend : (y, t) ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧ v ∈ centeredFaceBox a q)
      (x, t) (y, t) := by
  by_cases hxy : x ≤ y
  · let N := (y - x).natAbs
    have hN : y = x + (N : ℤ) := by dsimp [N]; omega
    rw [hN] at hend ⊢
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (x + (n : ℤ), t)) N
      (fun n hn => by
        rw [adjacent_iff_coords]
        left
        constructor
        · push_cast
          ring
        · rfl)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, add_zero] using hp
  · have hyx : y ≤ x := by omega
    let N := (x - y).natAbs
    have hN : x = y + (N : ℤ) := by dsimp [N]; omega
    have hEnd : y = x - (N : ℤ) := by omega
    rw [hEnd]
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (x - (n : ℤ), t)) N
      (fun n hn => by
        rw [adjacent_iff_coords]
        right
        left
        constructor
        · push_cast
          ring
        · rfl)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, sub_zero] using hp

private theorem box_path_y (a : Lattice) {q : ℕ} {x y t : ℤ}
    (hstart : (t, x) ∈ centeredFaceBox a q) (hend : (t, y) ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧ v ∈ centeredFaceBox a q)
      (t, x) (t, y) := by
  by_cases hxy : x ≤ y
  · let N := (y - x).natAbs
    have hN : y = x + (N : ℤ) := by dsimp [N]; omega
    rw [hN] at hend ⊢
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (t, x + (n : ℤ))) N
      (fun n hn => by
        rw [adjacent_iff_coords]
        right
        right
        left
        constructor
        · rfl
        · push_cast
          ring)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, add_zero] using hp
  · have hyx : y ≤ x := by omega
    let N := (x - y).natAbs
    have hN : x = y + (N : ℤ) := by dsimp [N]; omega
    have hEnd : y = x - (N : ℤ) := by omega
    rw [hEnd]
    have hp := rtc_with_mem_of_nat_chain (fun z => z ∈ centeredFaceBox a q)
      (fun n => (t, x - (n : ℤ))) N
      (fun n hn => by
        rw [adjacent_iff_coords]
        right
        right
        right
        constructor
        · rfl
        · push_cast
          ring)
      (fun n hn => by
        rw [mem_centeredFaceBox] at hstart hend ⊢
        simp only at hstart hend ⊢
        have hn' : (n : ℤ) ≤ (N : ℤ) := by exact_mod_cast hn
        constructor <;> omega)
    simpa only [Nat.cast_zero, sub_zero] using hp

private theorem box_path (a : Lattice) {q : ℕ} {x z : Lattice}
    (hx : x ∈ centeredFaceBox a q) (hz : z ∈ centeredFaceBox a q) :
    Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ centeredFaceBox a q ∧ v ∈ centeredFaceBox a q)
      x z := by
  have hmid : (z.1, x.2) ∈ centeredFaceBox a q := by
    rw [mem_centeredFaceBox] at hx hz ⊢
    exact ⟨hz.1, hx.2⟩
  have hx' : (x.1, x.2) ∈ centeredFaceBox a q := hx
  have hz' : (z.1, z.2) ∈ centeredFaceBox a q := hz
  exact (box_path_x a hx' hmid).trans (box_path_y a hmid hz')

private theorem seed_mem_own_centeredFaceBox (seed : Lattice) (q : ℕ) :
    seed ∈ centeredFaceBox seed q := by
  rw [mem_centeredFaceBox]
  omega

private theorem latticeRadius_le_of_mem_box {a z : Lattice} {q : ℕ}
    (hz : z ∈ centeredFaceBox a q) : latticeRadius a z ≤ q := by
  rw [mem_centeredFaceBox] at hz
  have h1 : |z.1 - a.1| ≤ (q : ℤ) := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
  have h2 : |z.2 - a.2| ≤ (q : ℤ) := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  rw [Int.abs_eq_natAbs] at h1 h2
  exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Every sufficiently small centred box lies on the bounded Jordan side of an
annular signed circuit.  Manhattan paths remain in the box throughout. -/
theorem mem_boundedInterior_of_mem_centeredFaceBox {h : Lattice → ℤ}
    {κ : ℤ} {γ : List Lattice} {seed z : Lattice} {r R q : ℕ}
    (D : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus seed r R γ)
    (hseed : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon D))
    (hqr : q < r) (hz : z ∈ centeredFaceBox seed q) :
    Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon D) := by
  apply mem_boundedComplementInterior_of_path D hseed
    {w | w ∈ centeredFaceBox seed q}
  · intro w hw hwD
    have hwle := latticeRadius_le_of_mem_box hw
    have hwge := (List.forall_iff_forall_mem.mp hann w hwD).2
    omega
  · exact box_path seed (seed_mem_own_centeredFaceBox seed q) hz

private theorem mem_interior_of_mem_component_of_representative_mem_interior
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {κ : ℤ} {δ : List Lattice}
    (D : SignedAgreementCircuit h κ δ)
    (hrep : Pick.toReal C.representative ∈
      boundedComplementInterior (agreementCircuitPolygon D))
    {z : Lattice} (hz : z ∈ C.1) :
    Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon D) := by
  have hrepCC : Pick.toReal C.representative ∈ connectedComponentIn
      (agreementCircuitPolygon D).boundaryᶜ (Pick.toReal C.representative) :=
    mem_connectedComponentIn hrep.1
  have hzC : z ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  have hzCC0 := toReal_mem_planarComponent_of_mem_complementComponent
    C.2.2.choose_spec.1 hzC
  have hzCC := planarComponent_subset_of_surroundingAgreementCircuit D hzCC0
  have hrepW := ((mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon D) (agreementCircuitPolygon_isSimple D) _).mp hrep).2
  have hconst := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon D)
    (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn hrepCC hzCC
  apply (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon D)
    (agreementCircuitPolygon_isSimple D) _).mpr
  refine ⟨toReal_oddFace_not_mem_agreementCircuitPolygon_boundary D
    (oddFace_of_mem_complementComponent C.2.2.choose_spec.1 hzC), ?_⟩
  exact fun hw => hrepW (hconst.trans hw)

private theorem potential_eq_zero_or_two_mul_representative_of_even
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {z : Lattice} (hz : EvenFace z) :
    C.potential z = 0 ∨ C.potential z = 2 * C.potential C.representative := by
  by_cases hne : C.potential z = 0
  · exact Or.inl hne
  · exact Or.inr (potential_eq_two_mul_representative_of_even_of_ne_zero C hz hne)

/-- Exact deterministic localization behind the fixed-ratio wide-shell lower
bound.  The literal nested event and unequal endpoint potentials are the only
geometric inputs; in particular there is no `radius_mem_shell` premise. -/
theorem native_manuscript_shell_lower_certificate
    {ω : Environment} (i : OddFaceIndex) (hfinite : FiniteComponentAt i.1 ω)
    {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A outerSign innerSign)
    {u v : Lattice} (hu : u ∈ G.outer) (hv : v ∈ G.inner)
    (hne : componentPotential (normalizedHeight ω) i.1 hfinite v ≠
      componentPotential (normalizedHeight ω) i.1 hfinite u)
    (hA : 16 ≤ A) :
    componentPotential (normalizedHeight ω) i.1 hfinite v =
        2 * componentPotential (normalizedHeight ω) i.1 hfinite i.1 ∧
      componentPotential (normalizedHeight ω) i.1 hfinite u = 0 ∧
      componentPotential (normalizedHeight ω) i.1 hfinite seed =
        2 * componentPotential (normalizedHeight ω) i.1 hfinite i.1 ∧
      Pick.toReal i.1 ∈ boundedComplementInterior (agreementCircuitPolygon G.outer_signed) ∧
      (↑(centeredFaceBox seed (A - 2)) : Set Lattice) ⊆
        dualFill (normalizedHeight ω) i.1 hfinite ∧
      (A : ℝ) < dualRadius (normalizedHeight ω) i.1 hfinite ∧
      dualRadius (normalizedHeight ω) i.1 hfinite ≤ 128 * (A : ℝ) := by
  let C := BoundedOddComponent.ofSeed i.1 i.2 hfinite
  have hCpot (z : Lattice) : C.potential z =
      componentPotential (normalizedHeight ω) i.1 hfinite z :=
    BoundedOddComponent.potential_ofSeed i.1 i.2 hfinite z
  have hCfill : C.fill = dualFill (normalizedHeight ω) i.1 hfinite :=
    BoundedOddComponent.fill_ofSeed i.1 i.2 hfinite
  obtain ⟨E⟩ := nonempty_nativeExteriorEnclosure C
  have hneC : C.potential v ≠ C.potential u := by
    simpa only [hCpot] using hne
  have hvEven : EvenFace v := (List.forall_iff_forall_mem.mp G.inner_signed.path.1 v hv).1
  have huEven : EvenFace u := (List.forall_iff_forall_mem.mp G.outer_signed.path.1 u hu).1
  have hvBox : v ∈ centeredFaceBox seed (4 * A) :=
    (List.forall_iff_forall_mem.mp G.inner_ann v hv).1
  have hvOuter : Pick.toReal v ∈
      boundedComplementInterior (agreementCircuitPolygon G.outer_signed) :=
    mem_boundedInterior_of_mem_centeredFaceBox G.outer_signed G.outer_ann
      (G.nested G.inner_inside) (by omega) hvBox
  have hrepOuter : Pick.toReal C.representative ∈
      boundedComplementInterior (agreementCircuitPolygon G.outer_signed) := by
    by_contra hnot
    have heq := potential_eq_of_mem_signedCircuit_of_representative_not_mem_interior
      C G.outer_signed hnot hvOuter hu
    exact hneC heq
  have hu0 : C.potential u = 0 :=
    potential_eq_zero_of_mem_signedCircuit_of_representative_mem_interior
      C E G.outer_signed hrepOuter hu
  have hv0 : C.potential v ≠ 0 := by
    intro hvzero
    exact hneC (hvzero.trans hu0.symm)
  have hvval : C.potential v = 2 * C.potential C.representative :=
    potential_eq_two_mul_representative_of_even_of_ne_zero C hvEven hv0
  have hrepInner : Pick.toReal C.representative ∉
      boundedComplementInterior (agreementCircuitPolygon G.inner_signed) := by
    intro hin
    have hz := potential_eq_zero_of_mem_signedCircuit_of_representative_mem_interior
      C E G.inner_signed hin hv
    have hc := potential_representative_ne_zero C
    omega
  have hcentre : C.potential seed = 2 * C.potential C.representative := by
    have heq := potential_eq_of_mem_signedCircuit_of_representative_not_mem_interior
      C G.inner_signed hrepInner G.inner_inside hv
    exact heq.trans hvval
  have hfill : (↑(centeredFaceBox seed (A - 2)) : Set Lattice) ⊆ C.fill := by
    intro z hz
    have hzInt := mem_boundedInterior_of_mem_centeredFaceBox G.inner_signed G.inner_ann
      G.inner_inside (by omega) hz
    have heq := potential_eq_of_mem_signedCircuit_of_representative_not_mem_interior
      C G.inner_signed hrepInner hzInt hv
    apply mem_dualFill_of_componentPotential_ne_zero C.finite_complementComponent_representative
    change C.potential z ≠ 0
    rw [heq, hvval]
    have hc := potential_representative_ne_zero C
    omega
  have hiC : i.1 ∈ C.1 := by
    exact seed_mem_complementComponent (normalizedHeight ω) i.1
  have hiOuter := mem_interior_of_mem_component_of_representative_mem_interior
    C G.outer_signed hrepOuter hiC
  have hCrep : C.potential C.representative =
      componentPotential (normalizedHeight ω) i.1 hfinite i.1 :=
    (potential_mem_eq_representative C hiC).symm.trans (hCpot i.1)
  have hfillOuter : dualFill (normalizedHeight ω) i.1 hfinite ⊆ centeredFaceBox seed (32 * A) :=
    dualFill_subset_centeredFaceBox_of_enclosing_circuit_native G.outer_signed G.outer_ann
      i hiOuter hfinite
  have hcentre0 : C.potential seed ≠ 0 := by
    rw [hcentre]
    have hc := potential_representative_ne_zero C
    omega
  have hlower : (A : ℝ) < dualRadius (normalizedHeight ω) i.1 hfinite := by
    apply innerRadius_lt_dualRadius_of_potential_ne_zero hfinite G.inner_ann hv
    · simpa only [hCpot] using hv0
    · simpa only [hCpot seed, hCrep] using hcentre0
  have hupper := dualRadius_le_128_mul_of_mem_outerBox i hfinite hfillOuter (by omega)
  refine ⟨?_, ?_, ?_, hiOuter, ?_, hlower, hupper⟩
  · simpa only [hCpot v, hCrep] using hvval
  · simpa only [hCpot] using hu0
  · simpa only [hCpot seed, hCrep] using hcentre
  · intro z hz
    have hzC := hfill hz
    simpa only [hCfill] using hzC

/-- The literal nested event itself supplies a component satisfying the full
localized shell certificate. -/
theorem exists_native_manuscript_shell_lower_certificate
    {ω : Environment} (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {seed : Lattice} {A : ℕ} {outerSign innerSign : ℤ}
    (G : ManuscriptNestedSignedCircuits (normalizedHeight ω) seed A outerSign innerSign)
    (hsign : outerSign ≠ innerSign) {u v : Lattice}
    (hu : u ∈ G.outer) (hv : v ∈ G.inner) (hA : 16 ≤ A) :
    ∃ i : OddFaceIndex,
      componentPotential (normalizedHeight ω) i.1 (hfinite i) v =
          2 * componentPotential (normalizedHeight ω) i.1 (hfinite i) i.1 ∧
        componentPotential (normalizedHeight ω) i.1 (hfinite i) u = 0 ∧
        componentPotential (normalizedHeight ω) i.1 (hfinite i) seed =
          2 * componentPotential (normalizedHeight ω) i.1 (hfinite i) i.1 ∧
        Pick.toReal i.1 ∈
          boundedComplementInterior (agreementCircuitPolygon G.outer_signed) ∧
        (↑(centeredFaceBox seed (A - 2)) : Set Lattice) ⊆
          dualFill (normalizedHeight ω) i.1 (hfinite i) ∧
        (A : ℝ) < dualRadius (normalizedHeight ω) i.1 (hfinite i) ∧
        dualRadius (normalizedHeight ω) i.1 (hfinite i) ≤ 128 * (A : ℝ) := by
  obtain ⟨i, hne⟩ := exists_componentPotential_ne_of_manuscriptNestedSignedCircuits
    hfinite G hsign hu hv
  exact ⟨i, native_manuscript_shell_lower_certificate i (hfinite i) G hu hv hne hA⟩

end

end SquareIce.Analysis.O2NativeCelwideTwoCircuit
