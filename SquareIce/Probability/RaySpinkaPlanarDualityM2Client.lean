import SquareIce.Probability.RaySpinkaPlanarDualityM2

/-!
# Nontrivial clients for the DCHLRR relation and segment development
-/

namespace SquareIce.RaySpinka.PlanarDuality.Client

open SquareIce.RaySpinka.PlanarDuality
open SquareIce.RaySpinka.HeightRSW

/-- The ordinary horizontal unit edge from `(0,0)` to `(1,0)`. -/
def ordinaryEdge : List Vertex := [(0, 0), (1, 0)]

/-- The diagonal unit edge from `(1,1)` back to `(0,0)`. -/
def diagonalEdge : List Vertex := [(1, 1), (0, 0)]

lemma ordinaryEdge_chain : ordinaryEdge.IsChain OrdinaryAdjacent := by
  decide

lemma diagonalEdge_chain : diagonalEdge.IsChain CrossAdjacent := by
  decide

lemma origin_mem_ordinary_trace : toPlane (0, 0) ∈ PathTrace ordinaryEdge := by
  refine ⟨(0, 0), (1, 0), ⟨[], [], rfl⟩, ?_⟩
  exact left_mem_segment ℝ _ _

lemma origin_mem_diagonal_trace : toPlane (0, 0) ∈ PathTrace diagonalEdge := by
  refine ⟨(1, 1), (0, 0), ⟨[], [], rfl⟩, ?_⟩
  exact right_mem_segment ℝ _ _

/-- A genuine meeting of two unit polylines uses the general intersection
theorem to recover a lattice vertex common to the original lists. -/
theorem ordinary_and_diagonal_meeting_has_shared_vertex :
    ∃ z : Vertex, z ∈ ordinaryEdge ∧ z ∈ diagonalEdge :=
  exists_common_vertex_of_ordinary_cross_trace_intersection
    ordinaryEdge_chain diagonalEdge_chain
    ⟨origin_mem_ordinary_trace, origin_mem_diagonal_trace⟩

/-- With generic complementary threshold labels on *all* vertices, the two
traces are disjoint. The client uses the same paths, so in any actual height
assignment realizing both label restrictions the pictured origin meeting is
impossible. -/
theorem ordinary_low_diagonal_high_disjoint (h : Vertex → ℤ)
    (hordinary : ∀ z ∈ ordinaryEdge, h z ≤ 0)
    (hdiagonal : ∀ z ∈ diagonalEdge, 0 < h z) :
    Disjoint (PathTrace ordinaryEdge) (PathTrace diagonalEdge) :=
  disjoint_pathTrace_of_ordinary_le_cross_gt
    ordinaryEdge_chain diagonalEdge_chain h 0 hordinary hdiagonal

/-- The frozen-boundary countermodel is available through its public,
source-shaped interface, including the simple diagonal circuit certificate.
-/
theorem parityCountermodel :
    diamondCircuitPolygon.IsSimple ∧
      (∀ v ∈ boundaryList, SquareIce.EvenFace v) ∧ ¬ Even (1 : ℤ) ∧
      DiamondAdmissible ∧
      BoundarySeparated diamondQuad diamondHom.1 0 ∧ (0 : ℤ) ≤ 1 ∧
      CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
        diamondHom.1 {t : ℤ | 1 ≤ t} ∧
      ¬ CrossingIn diamondQuad.D diamondQuad.ab diamondQuad.cd DiamondCross
        diamondHom.1 {1} := by
  exact ⟨diamondCircuitPolygon_isSimple,
    diamond_circuit_even_and_level_odd.1, diamond_circuit_even_and_level_odd.2,
    diamond_level_collapse_needs_parity⟩

/-- A star axial two-step really is not a diagonal step, exercising the whole
coordinate classification rather than only the diagonal inclusion. -/
theorem axial_star_step_is_not_diagonal :
    StarAdjacent (0, 0) (2, 0) ∧ ¬ CrossAdjacent (0, 0) (2, 0) := by
  constructor
  · apply starAdjacent_of_axial_two
    left
    decide
  · decide

/-- The exact source relation converts a one-edge diagonal crossing into a
one-edge star crossing without changing either endpoint or the level set. -/
theorem diagonal_crossing_upgrades_to_star :
    CrossingIn Set.univ {(0, 0)} {(1, 1)} CrossAdjacent
      (fun _ => (2 : ℤ)) {2} →
    CrossingIn Set.univ {(0, 0)} {(1, 1)} StarAdjacent
      (fun _ => (2 : ℤ)) {2} :=
  crossCrossing_subset_starCrossing Set.univ {(0, 0)} {(1, 1)}
    (fun _ => (2 : ℤ)) {2}

/-- The arbitrary two-vertex `Quad` remains a compiled obstruction to deleting
the planar blocking input from the integrated half-bound. -/
def genericQuadObstruction := abstractQuad_not_blocking

end SquareIce.RaySpinka.PlanarDuality.Client
