import SquareIce.TorusLimit.PlanarExternalBoundaryExhaustion
import SquareIce.TorusLimit.PlanarExternalExteriorSides

/-! # Native radius-one client of the exterior side characterization -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

lemma innermost_complementComponent_finite_client :
    (complementComponent NestedTent.height innermostSeed).Finite := by
  rw [innermostComplementComponent_eq]
  exact innermostOddFaces_finite

/-- Every one of the sixteen actual oriented radius-two circuit edges now has
its component/unbounded-exterior side data. -/
theorem innermost_orientedExternalEdge_planarExteriorSideData
    {e : Lattice × Lattice} (he : e ∈ innermostOrientedExternalEdges) :
    planarExteriorSideData NestedTent.height innermostSeed e := by
  apply (mem_planarExternalBoundary_iff_planarExteriorSideData
    oddFace_innermostSeed innermost_complementComponent_finite_client e).mp
  rw [innermost_planarExternalBoundaryEdges_eq_oriented]
  exact he

/-- Concrete nonvacuity in the native NestedTent model: the northeast edge
from `(2,0)` to `(1,1)` has inside cell `(1,0)` and unbounded outside cell
`(2,1)`. -/
theorem innermost_northeast_planarExteriorSideCut_client :
    planarExteriorSideCut NestedTent.height innermostSeed (1, 0) (2, 1) := by
  apply Or.inl
  refine ⟨?_, ?_, ?_⟩
  · exact seed_mem_complementComponent _ _
  · rw [mem_innermostComplementComponent_iff_radius]
    norm_num [NestedTent.radius]
  · have hout : Pick.toReal (2, 1) ∈ innermostExterior := by
      norm_num [innermostExterior, innermostPlaneL1, Pick.toReal]
    have hU := innermost_exterior_subset_compl_filled hout
    rw [← innermost_planarComponent_eq_openDiamond] at hU
    exact hU

/-- The corresponding exact external-edge membership is obtained by the new
reverse inclusion, independently of the previous exhaustive finite
circuit calculation. -/
theorem innermost_northeast_mem_planarExternalBoundary_client :
    ((2, 0), (1, 1)) ∈ planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal innermostSeed)) := by
  have hs := innermost_northeast_planarExteriorSideCut_client
  have hpair : ((1, 0) : Lattice) + ((1, 1) : Lattice) = ((2, 1) : Lattice) := by decide
  have hs' : planarExteriorSideCut NestedTent.height innermostSeed
      (1, 0) ((1, 0) + (1, 1)) := by
    rw [hpair]
    exact hs
  exact (mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut
    oddFace_innermostSeed innermost_complementComponent_finite_client
      (v := (1, 0)) (by norm_num [OddFace, Int.odd_iff])).mpr hs'

end SquareIce.FiniteParentExternalBoundary
