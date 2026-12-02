import SquareIce.TorusLimit.PlanarExternalNoncrossing
import SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient

/-!
# Native client of exterior noncrossing

This is a nonvacuity check on the existing NestedTent component. Its ordered
signed circuit uses the new general noncrossing `IsCycles` theorem, not the
concrete graph's separately computed two-regularity or a reachability input.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.FiniteParentExternalBoundary.ExteriorNoncrossingClient

open TorusLimit InfiniteVolume NestedTent
open SquareIce.FiniteParentExternalBoundary

noncomputable section

/-- The existing finite component supports the ordered-circuit theorem with
its `IsCycles` input discharged by the new general noncrossing proof. Neither
its old concrete two-regularity computation nor `hreach` is used here. -/
theorem innermost_exists_ordered_planarExternalBoundary_without_cycleInput :
    ∃ (S : ExteriorInterfaceSeed innermostOrderedComponent)
      (p : (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Walk S.u S.u),
      p.IsCycle ∧
      (∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
        (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
          (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
            (Pick.toReal innermostSeed))) ∧
      SignedAgreementCircuit NestedTent.height (-1) p.support := by
  obtain ⟨S, _hwU, he⟩ :=
    exists_planarExternalInterfaceSeed_boundedOddComponent innermostOrderedComponent
  have hcyc : (planarExternalBoundaryGraph innermostOrderedComponent).IsCycles :=
    TorusLimit.PlanarExternalNoncrossing.planarExternalBoundaryGraph_isCycles
      innermostOrderedComponent
  obtain ⟨p, hp, hexternal, hsigned⟩ :=
    exists_ordered_planarExternalBoundary_of_isCycles
      innermostOrderedComponent S he hcyc
  have hconst : innermostOrderedComponent.potential innermostSeed =
      innermostOrderedComponent.potential innermostOrderedComponent.representative := by
    unfold BoundedOddComponent.potential
    apply componentPotential_eq_seed_of_mem_actual
      (componentPotential_gradient NestedTent.height
        innermostOrderedComponent.representative
        innermostOrderedComponent.finite_complementComponent_representative)
    rw [innermostOrderedComponent.complementComponent_representative]
    exact seed_mem_complementComponent NestedTent.height innermostSeed
  have hpot : innermostOrderedComponent.potential innermostOrderedComponent.representative = -1 := by
    calc
      innermostOrderedComponent.potential innermostOrderedComponent.representative =
          innermostOrderedComponent.potential innermostSeed := hconst.symm
      _ = componentPotential NestedTent.height innermostSeed finite_innermost innermostSeed :=
        BoundedOddComponent.potential_ofSeed innermostSeed oddFace_innermostSeed
          finite_innermost innermostSeed
      _ = -1 := potential_innermost_axis.2.1
  rw [hpot] at hsigned
  have hplanar : connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostOrderedComponent.representative) =
    connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) :=
    planarComponent_eq_of_complementComponent_eq
      innermostOrderedComponent.2.2.choose_spec.1 oddFace_innermostSeed
      innermostOrderedComponent.complementComponent_representative
  have hexternal' : ∀ {u z : Lattice}, s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
        (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
          (Pick.toReal innermostSeed)) := by
    intro u z
    rw [← hplanar]
    exact hexternal
  exact ⟨S, p, hp, hexternal', hsigned⟩

end
end SquareIce.FiniteParentExternalBoundary.ExteriorNoncrossingClient
