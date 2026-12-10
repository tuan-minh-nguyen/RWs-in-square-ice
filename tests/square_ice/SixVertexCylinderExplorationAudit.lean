import SquareIce.SixVertexCylinderAlternatingBethe
import SquareIce.Probability.DCKMOCylinderComponentLaw

set_option autoImplicit false
set_option warningAsError true

open Filter Finset
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped Topology Classical

-- The long-cylinder estimate supplies an actual exploration with two
-- distinct high-crossing components at width sixteen and level spacing four.
example : ∀ᶠ m : ℕ in atTop,
    ∃ (S : Fin 4 → Fin 16) (f : Fin 16 → Fin (m + 2) → ℤ)
      (hf : f ∈ cylinderHeightFinset 15 (m + 1) 8 0)
      (hA : HasCylinderAlternatingCrossingsAt f 4 2 S),
      Function.Injective S ∧
        Function.Injective (cylinderAlternatingHighComponent (by decide : 2 * 8 = 16)
          (by decide : (2 : ℤ) < 4) hf hA) := by
  filter_upwards [eventually_cylinder_alternating_exploration_bethe_lower
    (N := 15) (K := 4) (r := 1) (by decide) (by decide) (by decide) (by decide)
    (ε := 1) (by norm_num)] with m hm
  obtain ⟨S, f, hf, hA, _⟩ := hm
  exact ⟨S, f, hf, hA, hA.starts_injective,
    cylinderAlternatingHighComponent_injective (by decide) (by decide) hf hA⟩

example {N m k n : ℕ} (hhalf : 2 * k = N + 1) {S : Fin (2 * n) → Fin (N + 1)}
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    {K : ℤ} (hK : 2 < K) (hA : HasCylinderAlternatingCrossingsAt f K n S)
    (J : Finset (Fin (m + 2))) (hJ : J.card ≤ 6) :
    ∃ U : Finset {i : Fin (2 * n) // i.val % 2 ≠ 0}, n ≤ 2 * U.card ∧
      ∀ i ∈ U, ∀ j ∈ J,
        n * (cylinderComponentRow (cylinderAlternatingHighComponent hhalf hK hf hA i) j).card ≤
          12 * (N + 1) :=
  exists_half_alternatingHighComponents_narrow_rows hhalf hK hf hA J hJ


-- The complement of the revealed clusters, including faces adjacent to the
-- unrevealed components, has a planar lift that preserves the row.
example {N m k : ℕ} (hhalf : 2 * k = N + 1)
    {S : Fin 4 → Fin (N + 1)} {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : f ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt f 4 2 S) :
    let D := (cylinderLowerCluster f 1 (cylinderAlternatingZeroStarts (n := 2) S))ᶜ
    ∃ e : D ↪ (ℤ × ℤ), ∀ u : D,
      cylinderColumn (N + 1) (e u).1 = u.1.1 ∧ (e u).2 = (u.1.2.val : ℤ) := by
  obtain ⟨e, he, _⟩ := exists_planarEmbedding_alternatingExterior hhalf
    (by decide) (by decide) hf hA
  exact ⟨e, he⟩

#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderFaceAdjacent_symm
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.pathHeightDifference_east
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.pathHeightDifference_north
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderHalfEdge.periodic_height_next
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_throughPath_on_levelInterface
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.not_reachable_above_of_interlaced_crossings
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderFaceGraph
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderFaceGraph_component_eq_of_adjacent
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderComponentHeights
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.conditionedCylinderHeightComponentEquiv
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.conditionedCylinderHeightComponentEquiv_apply
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderComponentHeights_nonempty
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.card_conditionedCylinderHeights_eq_prod
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderAlternatingZeroStarts
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_alternating_cluster_revelation_probability_ge
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasComponentVerticalLevelCrossing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasComponentVerticalLevelCrossing.exists_slice
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_intermediate_unrevealed_face
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderAlternatingComponentEvent
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.alternatingCrossingsAt_iff_componentEvents
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.alternatingClusterRevelation_probability_eq_prod
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_alternatingComponentProduct_of_config_probability_lower
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.not_reachable_outside_cylinderLowerCluster_of_interlaced
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.alternatingHighStart_mem_unrevealed
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderAlternatingHighComponent
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderAlternatingHighComponent_injective
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.alternatingClusterRevelation_probability_eq_prod_highCrossings
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderComponentRow
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_half_alternatingHighComponents_narrow_rows
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.eventually_cylinder_alternating_exploration_bethe_lower
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.eventually_cylinder_alternating_exploration_power_lower
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_corner_height
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasCylinderAlternatingCrossingsAt.exists_fixedLevelTwoCrossings_bracketing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.HasRevealedVerticalLevelTwoCrossing.exists_path
#print axioms SquareIce.RaySpinka.DCKMOCylinderComponentLaw.exists_planar_ordinary_crossing_slice
#print axioms SquareIce.RaySpinka.DCKMOCylinderComponentLaw.exists_planar_revealedWalks_bracketing
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderEdgeSet.east_reverse
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.CylinderEdgeSet.north_reverse
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_planarEmbedding_above_levelInterface
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.mem_cylinderComponentHeights_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_planarEmbedding_outside_cylinderLowerCluster
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.exists_planarEmbedding_alternatingExterior
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.mem_cylinderRevealedComponentHeights_iff
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.unit_height_parity
#print axioms SquareIce.Environment.Torus.SixVertexRowTrace.cylinderClosedLowerCluster_of_adjacent
