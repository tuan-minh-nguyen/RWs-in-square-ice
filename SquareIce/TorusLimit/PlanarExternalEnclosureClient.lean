/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.PlanarExternalEnclosure
import SquareIce.Components.NestedTent

/-! # Native hole-active client of exterior-circuit enclosure -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.TorusLimit.PlanarExternalEnclosure.Client

open InfiniteVolume NestedTent

noncomputable section

/-- The radius-five actual NestedTent component, indexed by its set of odd
faces rather than by a seed-dependent record. -/
def childComponent : BoundedOddComponent NestedTent.height :=
  BoundedOddComponent.ofSeed seedChild oddFace_seedChild finite_child

/-- The tested active face is not itself in the outer component: this client
really exercises the hole/fill case `χ = -2`, not the seed-face case. -/
theorem seedInner_not_mem_childComponent : seedInner ∉ childComponent.1 := by
  change seedInner ∉ complementComponent NestedTent.height seedChild
  intro hmem
  exact Set.disjoint_left.mp inner_child_disjoint
    (seed_mem_complementComponent NestedTent.height seedInner) hmem

/-- The genuinely exhaustive exterior circuit supplied by the general
`IsCycles` result encloses the active inner face of the outer component. Every
vertex of that same circuit also has the proved zero native potential. -/
theorem child_exterior_encloses_hole_active_face :
    ∃ (S : ExteriorInterfaceSeed childComponent)
      (p : (dualBoundaryGraph childComponent.1).Walk S.u S.u),
      p.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
          (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
            (Pick.toReal childComponent.representative))) ∧
      ∃ cc : SignedAgreementCircuit NestedTent.height
          (childComponent.potential childComponent.representative) p.support,
        Pick.toReal seedInner ∈ boundedComplementInterior (agreementCircuitPolygon cc) ∧
        ∀ a ∈ p.support, componentPotential NestedTent.height childComponent.representative
          childComponent.finite_complementComponent_representative a = 0 := by
  obtain ⟨S, _hwU, he⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent childComponent
  obtain ⟨p, hp, hexternal, cc⟩ :=
    PlanarExternalNoncrossing.exists_ordered_planarExternalBoundary childComponent S he
  have hx : childComponent.potential seedInner ≠ 0 := by
    rw [childComponent, BoundedOddComponent.potential_ofSeed]
    exact inner_child_active_at_inner_face.2
  refine ⟨S, p, hp, hexternal, cc, ?_, ?_⟩
  · exact PlanarExternalEnclosure.mem_interior_of_componentPotential_ne_zero
      childComponent hp hexternal cc hx
  · intro a ha
    exact PlanarExternalEnclosure.componentPotential_eq_zero_of_mem_support
      childComponent hp cc ha

/-- The radius-three actual NestedTent component. -/
def innerComponent : BoundedOddComponent NestedTent.height :=
  BoundedOddComponent.ofSeed seedInner oddFace_seedInner finite_inner

/-- Two independently constructed actual exterior cycles obtain the strict
parent inclusion from their opposite native signs and common active face. -/
theorem inner_child_exterior_strict_nesting :
    ∃ (SC : ExteriorInterfaceSeed innerComponent) (SD : ExteriorInterfaceSeed childComponent)
      (p : (dualBoundaryGraph innerComponent.1).Walk SC.u SC.u)
      (q : (dualBoundaryGraph childComponent.1).Walk SD.u SD.u),
      p.IsCycle ∧ q.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
          (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
            (Pick.toReal innerComponent.representative))) ∧
      (∀ {u z : Lattice}, s(u, z) ∈ q.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
          (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
            (Pick.toReal childComponent.representative))) ∧
      ∃ (cc : SignedAgreementCircuit NestedTent.height
          (innerComponent.potential innerComponent.representative) p.support)
        (dd : SignedAgreementCircuit NestedTent.height
          (childComponent.potential childComponent.representative) q.support),
        boundedComplementInterior (agreementCircuitPolygon cc) ⊂
            boundedComplementInterior (agreementCircuitPolygon dd) ∨
          boundedComplementInterior (agreementCircuitPolygon dd) ⊂
            boundedComplementInterior (agreementCircuitPolygon cc) := by
  have hsignInner : innerComponent.potential innerComponent.representative = 1 := by
    calc
      innerComponent.potential innerComponent.representative =
          innerComponent.potential seedInner := by
        symm
        unfold innerComponent BoundedOddComponent.potential
        apply componentPotential_eq_seed_of_mem_actual
          (componentPotential_gradient NestedTent.height
            (BoundedOddComponent.ofSeed seedInner oddFace_seedInner finite_inner).representative
            (BoundedOddComponent.ofSeed seedInner oddFace_seedInner finite_inner).finite_complementComponent_representative)
        rw [(BoundedOddComponent.ofSeed seedInner oddFace_seedInner finite_inner).complementComponent_representative]
        exact seed_mem_complementComponent NestedTent.height seedInner
      _ = componentPotential NestedTent.height seedInner finite_inner seedInner :=
        BoundedOddComponent.potential_ofSeed seedInner oddFace_seedInner finite_inner seedInner
      _ = 1 := potential_inner_axis.2.1
  have hsignChild : childComponent.potential childComponent.representative = -1 := by
    calc
      childComponent.potential childComponent.representative =
          childComponent.potential seedChild := by
        symm
        unfold childComponent BoundedOddComponent.potential
        apply componentPotential_eq_seed_of_mem_actual
          (componentPotential_gradient NestedTent.height
            (BoundedOddComponent.ofSeed seedChild oddFace_seedChild finite_child).representative
            (BoundedOddComponent.ofSeed seedChild oddFace_seedChild finite_child).finite_complementComponent_representative)
        rw [(BoundedOddComponent.ofSeed seedChild oddFace_seedChild finite_child).complementComponent_representative]
        exact seed_mem_complementComponent NestedTent.height seedChild
      _ = componentPotential NestedTent.height seedChild finite_child seedChild :=
        BoundedOddComponent.potential_ofSeed seedChild oddFace_seedChild finite_child seedChild
      _ = -1 := potential_child_axis.2.2.2.1
  have hxInner : innerComponent.potential seedInner ≠ 0 := by
    rw [innerComponent, BoundedOddComponent.potential_ofSeed]
    exact inner_child_active_at_inner_face.1
  have hxChild : childComponent.potential seedInner ≠ 0 := by
    rw [childComponent, BoundedOddComponent.potential_ofSeed]
    exact inner_child_active_at_inner_face.2
  obtain ⟨SC, _hwUC, heC⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent innerComponent
  obtain ⟨SD, _hwUD, heD⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent childComponent
  obtain ⟨p, hp, hexp, cc⟩ :=
    PlanarExternalNoncrossing.exists_ordered_planarExternalBoundary innerComponent SC heC
  obtain ⟨q, hq, hexq, dd⟩ :=
    PlanarExternalNoncrossing.exists_ordered_planarExternalBoundary childComponent SD heD
  refine ⟨SC, SD, p, q, hp, hq, hexp, hexq, cc, dd, ?_⟩
  have hsign : innerComponent.potential innerComponent.representative ≠
      childComponent.potential childComponent.representative := by
    rw [hsignInner, hsignChild]
    norm_num
  exact PlanarExternalEnclosure.interiors_ssubset_of_active_of_opposite_sign
    innerComponent childComponent hp hq hexp hexq cc dd hxInner hxChild hsign

end
end SquareIce.TorusLimit.PlanarExternalEnclosure.Client
