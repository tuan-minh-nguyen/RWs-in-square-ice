import SquareIce.TorusLimit.PlanarExternalExteriorSides

/-!
Source-reviewed candidate, NOT yet elaborated with Lean.
Base: bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d.
The full exterior edge set is determined by the finite physical component.
This is the deterministic prerequisite for measurable circuit selection.
-/

open Set Filter Topology
namespace SquareIce.TorusLimit
open InfiniteVolume

/-- The closure of a bounded odd component is precisely the union of its
closed odd diamonds. -/
theorem closure_planarComponent_eq_oddComponentDiamondCover
    {h : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed)
    (hF : (complementComponent h seed).Finite) :
    closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) =
      oddComponentDiamondCover h seed := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_oddComponentDiamondCover hF)
    rw [planarComponent_eq_oddComponentCarrier h hs]
    exact oddComponentCarrier_subset_diamondCover h seed
  · intro p hp
    obtain ⟨v, hv, hpD⟩ := mem_oddComponentDiamondCover_iff.mp hp
    exact closedOddDiamond_subset_closure_planarComponent hs
      (oddFace_of_mem_complementComponent hs hv) hv hpD

/-- Changing heights outside a fixed physical component does not change its
exterior edge set, even if the chosen seed changes. -/
theorem planarExternalBoundaryEdges_eq_of_same_finite_component
    {h k : Lattice → ℤ} {r s : Lattice} (hr : OddFace r) (hs : OddFace s)
    (hF : (complementComponent h r).Finite)
    (kF : (complementComponent k s).Finite)
    (hset : complementComponent h r = complementComponent k s) :
    planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) =
    planarExternalBoundaryEdges k
      (connectedComponentIn (embeddedAgreementEdges k)ᶜ (Pick.toReal s)) := by
  have hclosure :
      closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) =
        closure (connectedComponentIn (embeddedAgreementEdges k)ᶜ (Pick.toReal s)) := by
    rw [closure_planarComponent_eq_oddComponentDiamondCover hr hF,
      closure_planarComponent_eq_oddComponentDiamondCover hs kF]
    simp only [oddComponentDiamondCover, hset]
  have hfill :
      filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) =
        filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges k)ᶜ (Pick.toReal s)) := by
    unfold filledPlanarRegion
    rw [hclosure]
  have hcut (v w : Lattice) : planarExteriorSideCut h r v w ↔
      planarExteriorSideCut k s v w := by
    unfold planarExteriorSideCut
    rw [hset, hfill]
  rw [planarExternalBoundaryEdges_eq_planarExteriorSideData hr hF,
    planarExternalBoundaryEdges_eq_planarExteriorSideData hs kF]
  ext e
  simp only [Set.mem_setOf_eq, planarExteriorSideData, hcut]

end SquareIce.TorusLimit
