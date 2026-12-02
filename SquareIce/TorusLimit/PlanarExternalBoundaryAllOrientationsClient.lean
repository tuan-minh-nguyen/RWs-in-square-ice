import SquareIce.TorusLimit.PlanarExternalBoundaryAllOrientations
import SquareIce.TorusLimit.PlanarExternalBoundaryExhaustion

/-! # Concrete consumer of the all-orientation external-interface theorem -/

set_option warningAsError true

open Set Metric
namespace SquareIce

open TorusLimit InfiniteVolume NestedTent

namespace FiniteParentExternalBoundary

/-- Every one of the sixteen literal oriented radius-one external edges is
consumed by the new common all-orientation theorem. -/
theorem innermost_orientedExternalEdges_mem_dualBoundaryGraph {u z : Lattice}
    (he : (u, z) ∈ innermostOrientedExternalEdges) :
    (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Adj u z := by
  apply mem_dualBoundaryGraph_of_mem_planarExternalBoundary oddFace_innermostSeed
  rw [innermost_planarExternalBoundaryEdges_eq_oriented]
  exact he

/-- Explicit nonvacuous numerical instance of the general native client. -/
theorem innermost_externalEdge_twoZero_oneOne :
    (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Adj
      (2, 0) (1, 1) := by
  apply innermost_orientedExternalEdges_mem_dualBoundaryGraph
  norm_num [innermostOrientedExternalEdges]

end FiniteParentExternalBoundary
end SquareIce
