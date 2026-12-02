import SquareIce.TorusLimit.PlanarExternalReachability
import SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient

/-!
# Native client of exterior reachability

This is only a nonvacuity check on the existing NestedTent component. The
global theorem is in `PlanarExternalReachability`: unlike the earlier client,
this proof does not construct or assume the external graph's global
`Reachable` input.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.FiniteParentExternalBoundary.ExteriorReachabilityClient

open TorusLimit InfiniteVolume NestedTent
open SquareIce.FiniteParentExternalBoundary

noncomputable section

/-- The existing finite component supports the new no-`hreach` ordered-circuit
theorem. Its `IsCycles` computation is reused solely as a native client. -/
theorem innermost_exists_ordered_planarExternalBoundary_without_reachabilityInput :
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
  have hcyc : (planarExternalBoundaryGraph innermostOrderedComponent).IsCycles := by
    rw [innermostExternalGraph_eq_dual]
    exact innermostDualBoundaryGraph_isCycles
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
end SquareIce.FiniteParentExternalBoundary.ExteriorReachabilityClient
