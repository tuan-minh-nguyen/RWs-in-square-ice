import SquareIce.TorusLimit.PlanarExternalOrderedCircuit
import SquareIce.TorusLimit.PlanarExternalExteriorSidesClient

/-!
# Concrete NestedTent client of the ordered exterior-circuit reduction

The radius-one component has an already computed exhaustive dual interface.
It is exactly the planar external boundary, is two-regular, and is reachable.
Consequently the general reduction produces an unconditional ordered simple
exterior circuit with the native negative component-potential sign.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

noncomputable section

/-- The radius-one NestedTent component on its seed-independent index. -/
def innermostOrderedComponent : BoundedOddComponent NestedTent.height :=
  BoundedOddComponent.ofSeed innermostSeed oddFace_innermostSeed finite_innermost

/-- In this example the literal planar external graph is the entire already
computed dual-interface graph. -/
lemma innermostExternalGraph_eq_dual :
    planarExternalBoundaryGraph innermostOrderedComponent =
      dualBoundaryGraph (complementComponent NestedTent.height innermostSeed) := by
  ext u z
  change (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal innermostOrderedComponent.representative)) ↔
    dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z
  have hp : connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostOrderedComponent.representative) =
    connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) :=
    planarComponent_eq_of_complementComponent_eq
      innermostOrderedComponent.2.2.choose_spec.1 oddFace_innermostSeed
      innermostOrderedComponent.complementComponent_representative
  rw [hp, innermost_planarExternalBoundaryEdges_eq_oriented,
    innermostDualBoundaryAdj_iff]

/-- Nonvacuity: the general interface constructs an unconditional actual
simple exterior cycle, exhausts every literal planar external edge, and has
exactly the native component-potential sign `-1`. -/
theorem innermost_exists_ordered_planarExternalBoundary :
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
  have hroot : (dualBoundaryGraph
      (complementComponent NestedTent.height innermostSeed)).Reachable (2, 0) S.u := by
    apply innermostExternalVertices_reachable
    apply innermostDualBoundaryAdj_left_mem
    have hs := S.graphAdj
    change dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) S.u S.z at hs
    exact hs
  have hreach : ∀ {u z : Lattice},
      (planarExternalBoundaryGraph innermostOrderedComponent).Adj u z →
      (planarExternalBoundaryGraph innermostOrderedComponent).Reachable S.u u := by
    intro u z huz
    have huz' : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).Adj u z := by
      rw [← innermostExternalGraph_eq_dual]
      exact huz
    have hu : u ∈ innermostExternalVertices := innermostDualBoundaryAdj_left_mem huz'
    rw [innermostExternalGraph_eq_dual]
    exact hroot.symm.trans (innermostExternalVertices_reachable hu)
  obtain ⟨p, hp, hexternal, hsigned⟩ :=
    exists_ordered_planarExternalBoundary_of_isCycles_reachable
      innermostOrderedComponent S he hcyc hreach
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
end SquareIce.FiniteParentExternalBoundary
