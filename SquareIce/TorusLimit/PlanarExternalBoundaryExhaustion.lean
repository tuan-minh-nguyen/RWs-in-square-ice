import SquareIce.TorusLimit.PlanarExternalBoundaryConcrete
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Exhaustion of the concrete radius-one external boundary

The recovered `PlanarExternalBoundaryConcrete` module identifies the planar
component, its Jordan interior and its oriented dual-interface edge set.  This
module adds the finite circuit statement: every simple dual-interface cycle
rooted at `(2, 0)` has exactly the same undirected edge support as the actual
planar external boundary.  No assertion is made about arbitrary cycles in a
general dual-interface graph.
-/

open Set Metric
open scoped Topology

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

/-- The eight even faces on the radius-two external circuit. -/
def innermostExternalVertices : Set Lattice :=
  {(2, 0), (1, 1), (0, 2), (-1, 1), (-2, 0), (-1, -1), (0, -2), (1, -1)}

/-- The sixteen oriented edges of the radius-two circuit and its reversal. -/
def innermostOrientedExternalEdges : Set (Lattice × Lattice) :=
  {((2, 0), (1, 1)), ((1, 1), (0, 2)), ((0, 2), (-1, 1)),
    ((-1, 1), (-2, 0)), ((-2, 0), (-1, -1)), ((-1, -1), (0, -2)),
    ((0, -2), (1, -1)), ((1, -1), (2, 0)),
    ((1, 1), (2, 0)), ((0, 2), (1, 1)), ((-1, 1), (0, 2)),
    ((-2, 0), (-1, 1)), ((-1, -1), (-2, 0)), ((0, -2), (-1, -1)),
    ((1, -1), (0, -2)), ((2, 0), (1, -1))}

lemma mem_innermostExternalVertices_iff_radius {u : Lattice} :
    u ∈ innermostExternalVertices ↔ NestedTent.radius u = 2 := by
  simp only [innermostExternalVertices, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [NestedTent.radius]
  · intro hu
    unfold NestedTent.radius at hu
    rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy <;>
      simp only [hx, hy] at hu <;> (try simp only [Prod.ext_iff]) <;> omega

lemma dualBoundaryAdj_of_innermost_agreement_radius_two {u z : Lattice}
    (ha : AgreementDiagonal NestedTent.height u z)
    (hu : NestedTent.radius u = 2) :
    dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z := by
  rw [← mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj,
    mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff]
  refine ⟨ha, fun p hp => ?_⟩
  rw [nestedTent_planeL1_eq_of_mem_agreementSegment ha hp, hu]
  norm_num

/-- Exact oriented adjacency of the innermost dual-interface graph. -/
theorem innermostDualBoundaryAdj_iff {u z : Lattice} :
    dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z ↔
      (u, z) ∈ innermostOrientedExternalEdges := by
  constructor
  · intro h
    have ha : AgreementDiagonal NestedTent.height u z :=
      agreementDiagonal_of_dualBoundaryAdj_component oddFace_innermostSeed h
    have hu : NestedTent.radius u = 2 :=
      nestedTent_radius_eq_two_of_innermostDualBoundaryAdj h
    have hz : NestedTent.radius z = 2 :=
      (nestedTent_radius_eq_of_agreementDiagonal ha).trans hu
    have hu' : u ∈ innermostExternalVertices :=
      mem_innermostExternalVertices_iff_radius.mpr hu
    simp only [innermostExternalVertices, mem_insert_iff, mem_singleton_iff] at hu'
    rcases ha.1 with hd | hd | hd | hd <;> subst z <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff,
        NestedTent.radius] at *
  · intro h
    simp only [innermostOrientedExternalEdges, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl, rfl⟩ <;>
      apply dualBoundaryAdj_of_innermost_agreement_radius_two <;>
      norm_num [AgreementDiagonal, DiagonalAdjacent, EvenFace, NestedTent.height,
        NestedTent.profile, NestedTent.radius, evenSpin, signPow, Int.even_iff]

/-- The external planar edge set is precisely the explicit circuit and its
reversal, with both orientations retained. -/
theorem innermost_planarExternalBoundaryEdges_eq_oriented :
    planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal innermostSeed)) = innermostOrientedExternalEdges := by
  rw [innermost_planarExternalBoundaryEdges_eq_dualBoundary]
  ext ⟨u, z⟩
  exact innermostDualBoundaryAdj_iff

lemma innermostDualBoundaryAdj_left_mem {u z : Lattice}
    (h : dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z) :
    u ∈ innermostExternalVertices :=
  mem_innermostExternalVertices_iff_radius.mpr
    (nestedTent_radius_eq_two_of_innermostDualBoundaryAdj h)

/-- Each non-isolated vertex of this concrete interface has exactly two
neighbours. -/
lemma innermostDualBoundaryGraph_isCycles :
    (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).IsCycles := by
  intro v hv
  obtain ⟨w, hvw⟩ := hv
  have hv' := innermostDualBoundaryAdj_left_mem hvw
  simp only [innermostExternalVertices, mem_insert_iff, mem_singleton_iff] at hv'
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (2, 0) =
        {(1, 1), (1, -1)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (1, 1) =
        {(2, 0), (0, 2)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (0, 2) =
        {(1, 1), (-1, 1)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (-1, 1) =
        {(0, 2), (-2, 0)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (-2, 0) =
        {(-1, 1), (-1, -1)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (-1, -1) =
        {(-2, 0), (0, -2)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (0, -2) =
        {(-1, -1), (1, -1)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num
  · have hN : (dualBoundaryGraph
        (complementComponent NestedTent.height innermostSeed)).neighborSet (1, -1) =
        {(0, -2), (2, 0)} := by
      ext z
      simp only [SimpleGraph.mem_neighborSet, mem_insert_iff, mem_singleton_iff]
      change dualBoundaryAdj _ _ _ ↔ _
      rw [innermostDualBoundaryAdj_iff]
      norm_num [innermostOrientedExternalEdges, Prod.ext_iff]
      tauto
    rw [hN]
    norm_num

/-- Every vertex of the explicit interface is reachable from its first vertex. -/
lemma innermostExternalVertices_reachable {u : Lattice}
    (hu : u ∈ innermostExternalVertices) :
    (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Reachable
      (2, 0) u := by
  let G := dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)
  have h01 : G.Adj (2, 0) (1, 1) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h12 : G.Adj (1, 1) (0, 2) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h23 : G.Adj (0, 2) (-1, 1) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h34 : G.Adj (-1, 1) (-2, 0) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h45 : G.Adj (-2, 0) (-1, -1) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h56 : G.Adj (-1, -1) (0, -2) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  have h67 : G.Adj (0, -2) (1, -1) := innermostDualBoundaryAdj_iff.mpr (by
    simp [innermostOrientedExternalEdges])
  simp only [innermostExternalVertices, mem_insert_iff, mem_singleton_iff] at hu
  change G.Reachable (2, 0) u
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans
      h34.reachable).trans h45.reachable
  · exact ((((h01.reachable.trans h12.reachable).trans h23.reachable).trans
      h34.reachable).trans h45.reachable).trans h56.reachable
  · exact ((((h01.reachable.trans h12.reachable).trans h23.reachable).trans
      h34.reachable).trans h45.reachable).trans h56.reachable |>.trans h67.reachable

/-- In a locally finite graph consisting of cycles, every vertex reachable
from a simple cycle's root belongs to that cycle. -/
lemma mem_support_of_reachable_of_isCycle {G : SimpleGraph Lattice} [G.LocallyFinite]
    {a b : Lattice} {p : G.Walk a a} (hp : p.IsCycle) (hcyc : G.IsCycles)
    (hr : G.Reachable a b) : b ∈ p.support := by
  have adj_mem {x y : Lattice} (hx : x ∈ p.support) (hxy : G.Adj x y) :
      y ∈ p.support := by
    have hsub : p.toSubgraph.Adj x y :=
      (hp.adj_toSubgraph_iff_of_isCycles hcyc (p.mem_verts_toSubgraph.mpr hx) y).mpr hxy
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub.symm)
  have walk_mem : ∀ {x y : Lattice} (w : G.Walk x y), x ∈ p.support → y ∈ p.support := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hxy w ih =>
      intro hx
      exact ih (adj_mem hx hxy)
  exact hr.elim fun w => walk_mem w p.start_mem_support

/-- Every simple cycle at the chosen vertex exhausts the concrete interface. -/
theorem innermostDualBoundary_cycle_exhausts
    {p : (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Walk
      (2, 0) (2, 0)} (hp : p.IsCycle) {u z : Lattice}
    (h : (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Adj u z) :
    s(u, z) ∈ p.edges := by
  have hr : (dualBoundaryGraph
      (complementComponent NestedTent.height innermostSeed)).Reachable (2, 0) u :=
    innermostExternalVertices_reachable (innermostDualBoundaryAdj_left_mem h)
  have hu : u ∈ p.support := mem_support_of_reachable_of_isCycle hp
    innermostDualBoundaryGraph_isCycles hr
  have hsub : p.toSubgraph.Adj u z :=
    (hp.adj_toSubgraph_iff_of_isCycles innermostDualBoundaryGraph_isCycles
      (p.mem_verts_toSubgraph.mpr hu) z).mpr h
  exact SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub

/-- **Concrete external-circuit uniqueness and exhaustion.** Every simple
interface cycle rooted at `(2, 0)` has exactly the undirected edge support of
the literal planar external boundary of the recovered radius-one component.
The bounded Jordan side of this component is the radius-two open diamond by
`innermost_planarComponent_eq_jordan` and `innermost_jordan_eq_openDiamond`. -/
theorem radiusOne_externalBoundaryCircuit_unique
    {p : (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Walk
      (2, 0) (2, 0)} (hp : p.IsCycle) {u z : Lattice} :
    s(u, z) ∈ p.edges ↔
      (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
        (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
          (Pick.toReal innermostSeed)) := by
  constructor
  · intro he
    have hsub : p.toSubgraph.Adj u z :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
    have h := p.toSubgraph.adj_sub hsub
    rw [innermost_planarExternalBoundaryEdges_eq_graphEdges]
    exact h
  · intro he
    apply innermostDualBoundary_cycle_exhausts hp
    have he' := he
    rw [innermost_planarExternalBoundaryEdges_eq_graphEdges] at he'
    exact he'

end FiniteParentExternalBoundary
end SquareIce
