import SquareIce.Probability.RaySpinkaLevelTwoWinding

/-!
# Authentic diagonal-circuit client for corrected level-two blocking

The circuit is a finite source `×`-circuit, not an abstract graph.  Its height
is a genuine integer homomorphism: every ordinary source edge changes the
height by exactly one.  The high circuit has height `2`; all remaining even
vertices have height `0` and all odd vertices have height `1`.
-/

namespace SquareIce.RaySpinka.PlanarDuality.LevelTwoClient

open SquareIce
open SquareIce.RaySpinka.PlanarDuality

/-- Four distinct even source vertices in cyclic order. -/
def circuitVertices : List Vertex := [(0, 0), (1, 1), (2, 0), (1, -1)]

/-- The same diagonal circuit with its initial vertex repeated at the end. -/
def highCircuit : List Vertex := circuitVertices ++ [(0, 0)]

/-- The associated closed lattice polygon. -/
abbrev circuitPolygon : Pick.LatticePolygon where
  n := 4
  pos := by decide
  vert := ![(0, 0), (1, 1), (2, 0), (1, -1)]

/-- The polygon is simple by the general same-parity diagonal criterion. -/
theorem circuitPolygon_isSimple : circuitPolygon.IsSimple := by
  apply SquareIce.isSimple_of_injectiveDiagonalCycle
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i
  fin_cases i <;>
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩

/-- The high circuit uses only genuine diagonal source steps. -/
theorem highCircuit_chain : highCircuit.IsChain CrossAdjacent := by
  decide

/-- Every polygon edge occurs explicitly in the high circuit. -/
theorem circuitPolygon_boundary_subset : circuitPolygon.boundary ⊆ PathTrace highCircuit := by
  intro p hp
  simp only [Pick.LatticePolygon.boundary, Set.mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  fin_cases i <;>
    simp only [Pick.LatticePolygon.edgeSeg, circuitPolygon] at hi
  · change p ∈ segment ℝ (toPlane (0, 0)) (toPlane (1, 1)) at hi
    exact ⟨(0, 0), (1, 1), ⟨[], [(2, 0), (1, -1), (0, 0)], by decide⟩, hi⟩
  · change p ∈ segment ℝ (toPlane (1, 1)) (toPlane (2, 0)) at hi
    exact ⟨(1, 1), (2, 0), ⟨[(0, 0)], [(1, -1), (0, 0)], by decide⟩, hi⟩
  · change p ∈ segment ℝ (toPlane (2, 0)) (toPlane (1, -1)) at hi
    exact ⟨(2, 0), (1, -1), ⟨[(0, 0), (1, 1)], [(0, 0)], by decide⟩, hi⟩
  · change p ∈ segment ℝ (toPlane (1, -1)) (toPlane (0, 0)) at hi
    exact ⟨(1, -1), (0, 0), ⟨[(0, 0), (1, 1), (2, 0)], [], by decide⟩, hi⟩

/-- Every vertex of the explicit circuit is even. -/
lemma evenFace_of_mem_circuitVertices {v : Vertex} (hv : v ∈ circuitVertices) :
    SquareIce.EvenFace v := by
  simp only [circuitVertices, List.mem_cons, List.not_mem_nil, or_false] at hv
  classical
  rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩

/-- A genuine source height: boundary circuit values are `2`, other even
values are `0`, and odd values are `1`. -/
noncomputable def circuitHeight (v : Vertex) : ℤ := by
  classical
  exact if v ∈ circuitVertices then 2 else if SquareIce.EvenFace v then 0 else 1

theorem circuitHeight_high : ∀ z ∈ highCircuit, 1 < circuitHeight z := by
  intro z hz
  have hz' : z ∈ circuitVertices := by
    simp only [highCircuit, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hz
    · decide
  simp [circuitHeight, hz']

lemma circuitHeight_eq_two_of_mem {v : Vertex} (hv : v ∈ circuitVertices) :
    circuitHeight v = 2 := by
  classical
  simp [circuitHeight, hv]

lemma circuitHeight_eq_zero_of_not_mem {v : Vertex} (hv : v ∉ circuitVertices)
    (he : SquareIce.EvenFace v) : circuitHeight v = 0 := by
  classical
  simp [circuitHeight, hv, he]

lemma circuitHeight_eq_one_of_not_mem {v : Vertex} (hv : v ∉ circuitVertices)
    (he : ¬ SquareIce.EvenFace v) : circuitHeight v = 1 := by
  classical
  simp [circuitHeight, hv, he]

/-- The displayed height is an actual source integer homomorphism. -/
theorem circuitHeight_isHeight : SquareIce.IsHeight circuitHeight := by
  rw [SquareIce.isHeight_iff_adjacent]
  intro v w hvw
  have hpar := SquareIce.RaySpinka.evenVertex_iff_not_of_adjacent hvw
  by_cases hv : SquareIce.EvenFace v
  · have hw : ¬ SquareIce.EvenFace w := hpar.mp hv
    have hwc : w ∉ circuitVertices := fun hc => hw (evenFace_of_mem_circuitVertices hc)
    rw [circuitHeight_eq_one_of_not_mem hwc hw]
    by_cases hvc : v ∈ circuitVertices
    · rw [circuitHeight_eq_two_of_mem hvc]
      norm_num
    · rw [circuitHeight_eq_zero_of_not_mem hvc hv]
      norm_num
  · have hw : SquareIce.EvenFace w := by
      by_contra hnw
      exact hv (hpar.mpr hnw)
    have hvc : v ∉ circuitVertices := fun hc => hv (evenFace_of_mem_circuitVertices hc)
    rw [circuitHeight_eq_one_of_not_mem hvc hv]
    by_cases hwc : w ∈ circuitVertices
    · rw [circuitHeight_eq_two_of_mem hwc]
      norm_num
    · rw [circuitHeight_eq_zero_of_not_mem hwc hw]
      norm_num

/-- The clockwise circuit has winding minus one at its center. -/
theorem winding_center : circuitPolygon.winding (toPlane (1, 0)) = -1 := by
  let v : Fin 4 → Vertex := ![(0, 0), (1, 1), (2, 0), (1, -1)]
  let f : Fin 4 → ℤ := fun i =>
    Pick.LatticePolygon.edgeWind (Pick.toReal (v i))
      (Pick.toReal (v (i + 1))) (toPlane (1, 0))
  change ∑ i, f i = -1
  refine (Fin.sum_univ_four f).trans ?_
  dsimp [f, v]
  norm_num [Pick.LatticePolygon.edgeWind, Pick.cross, toPlane, Pick.toReal]

/-- The exterior point `(3,0)` has winding zero. -/
theorem winding_exterior : circuitPolygon.winding (toPlane (3, 0)) = 0 := by
  apply Pick.winding_eq_zero_of_right
  intro i
  fin_cases i
  · change ((0 : ℤ) : ℝ) < 3
    norm_num
  · change ((1 : ℤ) : ℝ) < 3
    norm_num
  · change ((2 : ℤ) : ℝ) < 3
    norm_num
  · change ((1 : ℤ) : ℝ) < 3
    norm_num

/-- The two distinguished points really have different winding numbers. -/
theorem winding_center_ne_exterior :
    circuitPolygon.winding (toPlane (1, 0)) ≠
      circuitPolygon.winding (toPlane (3, 0)) := by
  rw [winding_center, winding_exterior]
  decide

/-- An ordinary prefix from the center to a boundary vertex belongs to the
trace in the expected order; reversing it has exactly the same trace. -/
def ordinaryPrefix : List Vertex := [(1, 0), (1, 1)]

theorem ordinaryPrefix_chain : ordinaryPrefix.IsChain OrdinaryAdjacent := by decide

theorem center_mem_ordinaryPrefix : toPlane (1, 0) ∈ PathTrace ordinaryPrefix := by
  exact (mem_pathTrace_of_consecutive
    (γ := ordinaryPrefix) (u := (1, 0)) (v := (1, 1)) ⟨[], [], by decide⟩).1

/-- Reversal is not a new geometric input. -/
theorem ordinaryPrefix_reverse_trace :
    PathTrace ordinaryPrefix.reverse = PathTrace ordinaryPrefix :=
  pathTrace_reverse ordinaryPrefix

/-- No ordinary path with all heights at most one can run from the certified
inside point to the certified exterior point through this level-two circuit. -/
theorem no_low_path_between_center_and_exterior (γ : List Vertex)
    (hγ : γ.IsChain OrdinaryAdjacent)
    (hγle : ∀ z ∈ γ, circuitHeight z ≤ 1)
    (hp : toPlane (1, 0) ∈ PathTrace γ)
    (hq : toPlane (3, 0) ∈ PathTrace γ) : False := by
  have heq := nonempty_inter_pathTrace_of_ordinary_le_cross_gt_of_winding_ne
    circuitPolygon hγ highCircuit_chain circuitHeight hγle circuitHeight_high
    hp hq circuitPolygon_boundary_subset
  exact winding_center_ne_exterior heq

end SquareIce.RaySpinka.PlanarDuality.LevelTwoClient
