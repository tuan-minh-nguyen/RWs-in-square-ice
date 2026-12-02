import SquareIce.TorusLimit.PlanarExternalLocalTwoRegularity
import SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient

/-!
# Native NestedTent checks of local external regularity

These finite checks instantiate the exact four-ray reduction on the accepted
radius-one interface.  They are not a proof of the general planar noncrossing
exclusion.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent
open TorusLimit.PlanarExternalLocal

noncomputable section

/-- The actual NestedTent dual graph has no four-ray external cross. -/
theorem innermost_no_four_ray_cross_via_local_regularity : ∀ u : Lattice, ¬
    ((planarExternalBoundaryGraph innermostOrderedComponent).Adj u (u + (1, 1)) ∧
     (planarExternalBoundaryGraph innermostOrderedComponent).Adj u (u + (-1, 1)) ∧
     (planarExternalBoundaryGraph innermostOrderedComponent).Adj u (u + (-1, -1)) ∧
     (planarExternalBoundaryGraph innermostOrderedComponent).Adj u (u + (1, -1))) := by
  apply (planarExternalBoundaryGraph_isCycles_iff_no_four_ray_cross
    innermostOrderedComponent).mp
  rw [innermostExternalGraph_eq_dual]
  exact innermostDualBoundaryGraph_isCycles

/-- At the actual NestedTent root `(2,0)`, the native external neighbour set
has cardinality two. -/
theorem innermost_root_external_neighbor_ncard_eq_two :
    Set.ncard ((planarExternalBoundaryGraph innermostOrderedComponent).neighborSet (2, 0)) = 2 := by
  have hcyc : (planarExternalBoundaryGraph innermostOrderedComponent).IsCycles := by
    rw [innermostExternalGraph_eq_dual]
    exact innermostDualBoundaryGraph_isCycles
  apply hcyc
  refine ⟨(1, 1), ?_⟩
  rw [innermostExternalGraph_eq_dual]
  exact innermostDualBoundaryAdj_iff.mpr (by simp [innermostOrientedExternalEdges])

end
end SquareIce.FiniteParentExternalBoundary
