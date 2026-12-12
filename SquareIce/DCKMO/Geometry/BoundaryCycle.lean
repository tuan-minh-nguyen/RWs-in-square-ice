import SquareIce.DCKMO.Geometry.CycleConnectivity

/-!
# A boundary cycle surrounding a prescribed cell

We close a single exposed side by a simple path along the remaining
sides. If this cycle does not surround the prescribed cell, we take
the symmetric difference with its interior. We keep the prescribed
cell and remove the cycle edges from the exposed sides.
-/

set_option autoImplicit false
set_option warningAsError true

open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinkaGeneralHeight
open scoped symmDiff

namespace SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem cycle_of_exposed_side {V : Set Lattice} [Fintype V] (hV : V.Nonempty) :
    ∃ (a : Lattice) (p : latticeGraph.Walk a a), p.IsCycle ∧
      p.edges.toFinset.Nonempty ∧ p.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges V := by
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image V Prod.fst (Set.toFinite V) hV
  have hn : east z ∉ V := by
    intro he
    have := hmax _ he
    simp [east] at this
  let a : Lattice := (z.1, z.2 - 1)
  have he : s(a, z) ∈ ambientGeneratedFaceBoundaryEdges V :=
    (ambient_boundary_rightSide_iff z).mpr (Or.inl ⟨hz, hn⟩)
  have hadj := latticeGraph.mem_edgeSet.mp (ambient_boundary_subset_edgeSet he)
  let C := Walk.cons hadj Walk.nil
  have hC : C.IsTrail := by simp [C, Walk.isTrail_def]
  have hs : C.edges.toFinset ⊆ ambientGeneratedFaceBoundaryEdges V := by
    simpa [C] using he
  obtain ⟨p, hp, hE⟩ := exists_path_along_boundary_without_arc C hC hs
  refine ⟨a, Walk.cons hadj p, (Walk.cons_isCycle_iff p hadj).mpr
    ⟨hp, fun h => (hE _ h).2 (by simp [C])⟩, ⟨s(a, z), by simp⟩, ?_⟩
  intro e h
  rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | h
  · exact he
  · exact (hE _ h).1

/-- If every exposed side of $A$ is exposed in $V$, we remove all
these sides by taking the symmetric difference of the cell sets. -/
private theorem boundary_symmDiff_subset {V A : Set Lattice} [Fintype V] [Fintype A]
    [Fintype (V ∆ A : Set Lattice)]
    (h : ambientGeneratedFaceBoundaryEdges A ⊆ ambientGeneratedFaceBoundaryEdges V) :
    ambientGeneratedFaceBoundaryEdges (V ∆ A) ⊆
      ambientGeneratedFaceBoundaryEdges V \ ambientGeneratedFaceBoundaryEdges A := by
  have hr (z : Lattice) (hz : rightDualSide z ∈ ambientGeneratedFaceBoundaryEdges (V ∆ A)) :
      rightDualSide z ∈ ambientGeneratedFaceBoundaryEdges V \ ambientGeneratedFaceBoundaryEdges A := by
    have hi : rightDualSide z ∈ ambientGeneratedFaceBoundaryEdges A →
        rightDualSide z ∈ ambientGeneratedFaceBoundaryEdges V := fun he => h he
    simp only [ambient_boundary_rightSide_iff, Set.mem_symmDiff, Finset.mem_sdiff] at hz hi ⊢
    tauto
  have hu (z : Lattice) (hz : upperDualSide z ∈ ambientGeneratedFaceBoundaryEdges (V ∆ A)) :
      upperDualSide z ∈ ambientGeneratedFaceBoundaryEdges V \ ambientGeneratedFaceBoundaryEdges A := by
    have hi : upperDualSide z ∈ ambientGeneratedFaceBoundaryEdges A →
        upperDualSide z ∈ ambientGeneratedFaceBoundaryEdges V := fun he => h he
    simp only [ambient_boundary_upperSide_iff, Set.mem_symmDiff, Finset.mem_sdiff] at hz hi ⊢
    tauto
  have heast (p : Lattice) : upperDualSide (east p) = s(p, east p) := by simp [upperDualSide, east]
  have hnorth (p : Lattice) : rightDualSide (north p) = s(p, north p) := by simp [rightDualSide, north]
  intro e he
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : ColoringAdjacent u v := ambient_boundary_subset_edgeSet he
    rcases huv with huv | huv | huv | huv
    · rw [huv, ← heast] at he ⊢; exact hu _ he
    · rw [← huv, Sym2.eq_swap, ← heast] at he ⊢; exact hu _ he
    · rw [huv, ← hnorth] at he ⊢; exact hr _ he
    · rw [← huv, Sym2.eq_swap, ← hnorth] at he ⊢; exact hr _ he

/-- Every cell in a finite set lies inside a simple lattice cycle
consisting entirely of exposed sides of the set. -/
theorem exists_boundary_cycle {V : Set Lattice} [Fintype V] {x : Lattice} (hx : x ∈ V) :
    ∃ (a : Lattice) (p : latticeGraph.Walk a a), p.IsCycle ∧ x ∈ latticeCycleInterior p ∧
      ∀ e ∈ p.edges, e ∈ ambientGeneratedFaceBoundaryEdges V := by
  classical
  generalize hn : (ambientGeneratedFaceBoundaryEdges V).card = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    obtain ⟨a, p, hp, hne, hs⟩ := cycle_of_exposed_side (V := V) ⟨x, hx⟩
    by_cases h : x ∈ latticeCycleInterior p
    · exact ⟨a, p, hp, h, fun _ he => hs (List.mem_toFinset.mpr he)⟩
    let A := latticeCycleInterior p
    let _ : Fintype A := (latticeCycleInterior_finite p).fintype
    let _ : Fintype (V ∆ A : Set Lattice) := ((Set.toFinite V).symmDiff (Set.toFinite A)).fintype
    have hA : ambientGeneratedFaceBoundaryEdges A = p.edges.toFinset :=
      ambientGeneratedFaceBoundaryEdges_latticeCycleInterior p hp.isTrail
    have hsub := boundary_symmDiff_subset (V := V) (A := A) (hA ▸ hs)
    rw [hA] at hsub
    have hlt : (ambientGeneratedFaceBoundaryEdges (V ∆ A)).card < n := by
      rw [← hn]
      exact (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card (Finset.sdiff_ssubset hs hne))
    have hx' : x ∈ V ∆ A := Set.mem_symmDiff.mpr (Or.inl ⟨hx, h⟩)
    obtain ⟨b, q, hq, hi, he⟩ := ih _ hlt hx' rfl
    exact ⟨b, q, hq, hi, fun e hem => (Finset.mem_sdiff.mp (hsub (he e hem))).1⟩

end SquareIce.DCKMOQuadParity
