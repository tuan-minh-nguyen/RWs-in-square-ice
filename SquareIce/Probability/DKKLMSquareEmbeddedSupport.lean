import SquareIce.Probability.DKKLMSquareCircuitLaw

set_option warningAsError true

/-!
# Embedded support of an ordinary square-annulus circuit

At the scales `1 ≤ r` used in the DKKLM application, vertex support in the
square annulus implies support of the entire embedded circuit there.
-/

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaPlanarFKG

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private theorem convex_closedSquare (r : ℝ) : Convex ℝ (closedSquare r) := by
  unfold closedSquare
  exact (convex_Icc _ _).prod (convex_Icc _ _)

private theorem endpoint_mem_Icc_of_mem_segment {u v z r : ℝ}
    (hr : 1 ≤ r) (huv : |u - v| = 1)
    (hz : z ∈ segment ℝ u v) (hzr : z ∈ Set.Icc (-r) r) :
    u ∈ Set.Icc (-r) r ∨ v ∈ Set.Icc (-r) r := by
  by_cases hu : u ∈ Set.Icc (-r) r
  · exact Or.inl hu
  by_cases hv : v ∈ Set.Icc (-r) r
  · exact Or.inr hv
  exfalso
  simp only [Set.mem_Icc, not_and_or, not_le] at hu hv
  have hdist := abs_le.mp (le_of_eq huv)
  rcases hu with hul | huh <;> rcases hv with hvl | hvh
  · have hz' := (convex_Iio (-r)).segment_subset hul hvl hz
    exact (not_le_of_gt hz') hzr.1
  · linarith [hr]
  · linarith [hr]
  · have hz' := (convex_Ioi r).segment_subset huh hvh hz
    exact (not_le_of_gt hz') hzr.2

private theorem endpoint_mem_closedSquare_of_mem_segment {u v z : ℝ × ℝ} {r : ℝ}
    (hr : 1 ≤ r)
    (hadj : (|u.1 - v.1| = 1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ |u.2 - v.2| = 1))
    (hz : z ∈ segment ℝ u v) (hzr : z ∈ closedSquare r) :
    u ∈ closedSquare r ∨ v ∈ closedSquare r := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  change (u.1 + t * (v.1 - u.1) ∈ Set.Icc (-r) r) ∧
    (u.2 + t * (v.2 - u.2) ∈ Set.Icc (-r) r) at hzr
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have he := endpoint_mem_Icc_of_mem_segment hr hx
      (show u.1 + t * (v.1 - u.1) ∈ segment ℝ u.1 v.1 by
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩) hzr.1
    have hy' : u.2 + t * (v.2 - u.2) = u.2 := by rw [hy]; ring
    rw [hy'] at hzr
    rcases he with he | he
    · exact Or.inl ⟨he, hzr.2⟩
    · refine Or.inr ⟨he, ?_⟩
      simpa [hy] using hzr.2
  · have he := endpoint_mem_Icc_of_mem_segment hr hy
      (show u.2 + t * (v.2 - u.2) ∈ segment ℝ u.2 v.2 by
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩) hzr.2
    have hx' : u.1 + t * (v.1 - u.1) = u.1 := by rw [hx]; ring
    rw [hx'] at hzr
    rcases he with he | he
    · exact Or.inl ⟨hzr.1, he⟩
    · refine Or.inr ⟨?_, he⟩
      simpa [hx] using hzr.1

private theorem centre_adjacent_coordinates {u v : Lattice} (h : ColoringAdjacent u v) :
    (|(squareIceFaceCentre u).1 - (squareIceFaceCentre v).1| = 1 ∧
        (squareIceFaceCentre u).2 = (squareIceFaceCentre v).2) ∨
      ((squareIceFaceCentre u).1 = (squareIceFaceCentre v).1 ∧
        |(squareIceFaceCentre u).2 - (squareIceFaceCentre v).2| = 1) := by
  rcases h with rfl | h | rfl | h
  · left
    simp [squareIceFaceCentre, east]
  · subst u
    left
    simp [squareIceFaceCentre, east]
  · right
    simp [squareIceFaceCentre, north]
  · subst u
    right
    simp [squareIceFaceCentre, north]

/-- For `1 ≤ r`, the whole embedded trace of an ordinary circuit with the
prescribed vertex support lies in the actual square annulus. -/
theorem diagonalWalkTrace_subset_annulus_of_ordinarySquareAnnulusCircuit
    {r R : ℝ} (hr : 1 ≤ r) {v : (Set.univ : Set Lattice)}
    {p : (planarGraph Set.univ).Walk v v}
    (hp : ordinarySquareAnnulusCircuit r R p) :
    diagonalWalkTrace p ⊆ closedSquare R \ closedSquare r := by
  intro z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  have hu := hp.2.1 _ (p.getVert_mem_support i)
  have hv := hp.2.1 _ (p.getVert_mem_support (i + 1))
  refine ⟨(convex_closedSquare R).segment_subset hu.1 hv.1 hi, ?_⟩
  intro hzinner
  have hadj := centre_adjacent_coordinates (p.adj_getVert_succ i.isLt)
  rcases endpoint_mem_closedSquare_of_mem_segment hr hadj hi hzinner with he | he
  · exact hu.2 he
  · exact hv.2 he

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
