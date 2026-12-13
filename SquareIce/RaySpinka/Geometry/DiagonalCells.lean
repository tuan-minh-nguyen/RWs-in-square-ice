import SquareIce.DCKMO.Geometry.CycleConnectivity
import SquareIce.RaySpinka.Estimates.BoundaryNesting
import SquareIce.Components.Signs.SpinSigns

set_option autoImplicit false
set_option warningAsError true

/-!
# Connected regions of diagonal cells

We identify the vertices of the square grid with the even sublattice
and its cell centres with the odd sublattice. We include all four
corners of every selected cell in the region.
-/

open SquareIce InfiniteVolume RaySpinkaGeneralHeight
namespace SquareIce.RaySpinka.SelectedZero
open DCKMOBoundaryPushing FiniteColoringModel MaximalEvenDomain

/-- The even vertex corresponding to the grid point $p$. -/
def corner (p : Lattice) : Lattice := (p.1 + p.2, p.1 - p.2)

/-- The centre of the cell with upper right corner $p$. -/
def cell (p : Lattice) : Lattice := (p.1 + p.2 - 1, p.1 - p.2)

/-- The selected centres and their incident corners. -/
def region (V : Set Lattice) : Set Lattice :=
  (cell '' V) ∪ (corner '' generatedFaceDomain V)

theorem corner_even (z : Lattice) : EvenVertex (corner z) := by
  simp only [EvenVertex, corner, Int.even_iff]
  omega

theorem corner_injective : Function.Injective corner := by
  intro x y h
  simp only [corner, Prod.ext_iff] at h ⊢
  omega

theorem exists_corner_iff (z : Lattice) : (∃ p, corner p = z) ↔ EvenVertex z := by
  constructor
  · rintro ⟨p, rfl⟩
    exact corner_even p
  · intro h
    refine ⟨((z.1 + z.2) / 2, (z.1 - z.2) / 2), ?_⟩
    simp only [corner, Prod.ext_iff, EvenVertex, Int.even_iff] at h ⊢
    omega

theorem corner_adj_iff (p q : Lattice) :
    latticeGraph.Adj p q ↔ DiagonalAdjacent (corner p) (corner q) := by
  change ColoringAdjacent p q ↔ _
  simp only [ColoringAdjacent, DiagonalAdjacent, corner, east, north, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  omega

theorem cell_injective : Function.Injective cell := by
  intro x y h
  simp only [cell, Prod.ext_iff] at h ⊢
  omega

theorem cell_odd (z : Lattice) : ¬ EvenVertex (cell z) := by
  simp only [EvenVertex, cell, Int.even_iff]
  omega

theorem corner_cell_adj {z i : Lattice} (hi : i ∈ faceCorners z) :
    ColoringAdjacent (corner z) (cell i) := by
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, ColoringAdjacent,
    corner, cell, east, north, Prod.ext_iff] at hi ⊢
  omega

variable {V : Set Lattice} {u v : Lattice}

theorem region_finite (h : V.Finite) : (region V).Finite := by
  refine (h.image cell).union (Set.Finite.image corner ?_)
  refine (((h.union (h.image west)).union (h.image south)).union
    (h.image (west ∘ south))).subset ?_
  rintro z ⟨i, hi, hiv⟩
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl hiv))
  · exact Or.inl (Or.inl (Or.inr ⟨_, hiv, by simp [west, east]⟩))
  · exact Or.inl (Or.inr ⟨_, hiv, by simp [north, south]⟩)
  · exact Or.inr ⟨_, hiv, by simp [west, east, north, south]⟩

private theorem adjacent_cell {i : Lattice} (he : ColoringAdjacent (cell i) v) :
    ∃ z, v = corner z ∧ i ∈ faceCorners z := by
  rcases he with h | h | h | h
  · exact ⟨i, by simp [h, east, cell, corner], by simp [faceCorners]⟩
  · refine ⟨(i.1 - 1, i.2 - 1), ?_, by simp [faceCorners, east, north]⟩
    simp only [corner, cell, east, Prod.ext_iff] at h ⊢
    omega
  · refine ⟨(i.1, i.2 - 1), ?_, by simp [faceCorners, east, north]⟩
    simp only [corner, cell, north, Prod.ext_iff] at h ⊢
    omega
  · refine ⟨(i.1 - 1, i.2), ?_, by simp [faceCorners, east, north]⟩
    simp only [corner, cell, north, Prod.ext_iff] at h ⊢
    omega

private theorem adjacent_corner {z : Lattice} (he : ColoringAdjacent (corner z) v) :
    ∃ i ∈ faceCorners z, v = cell i := by
  rcases he with h | h | h | h <;>
    [refine ⟨north (east z), by simp [faceCorners], ?_⟩; refine ⟨z, by simp [faceCorners], ?_⟩;
     refine ⟨east z, by simp [faceCorners], ?_⟩; refine ⟨north z, by simp [faceCorners], ?_⟩] <;>
    simp only [corner, cell, east, north, Prod.ext_iff] at h ⊢ <;> omega

/-- Every exit from the region starts at a corner incident to a missing cell. -/
theorem region_exit (hu : u ∈ region V) (hv : v ∉ region V) (he : ColoringAdjacent u v) :
    ∃ z, u = corner z ∧ z ∈ generatedFaceDomain V ∧ ¬ faceCorners z ⊆ V := by
  rcases hu with ⟨i, hi, rfl⟩ | ⟨z, hz, rfl⟩
  · obtain ⟨z, rfl, hiz⟩ := adjacent_cell he
    exact (hv (Or.inr ⟨z, ⟨i, hiz, hi⟩, rfl⟩)).elim
  · obtain ⟨i, hiz, rfl⟩ := adjacent_corner he
    exact ⟨z, rfl, hz, fun h => hv (Or.inl ⟨i, h hiz, rfl⟩)⟩

private theorem centres_reach (hc : (latticeGraph.induce V).Preconnected) (i j : V) :
    Reach (region V) (cell i.1) (cell j.1) := by
  have p := hc i j
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    have h : ∃ z, u.1 ∈ faceCorners z ∧ v.1 ∈ faceCorners z := by
      rcases (show ColoringAdjacent u.1 v.1 from e) with h | h | h | h
      · exact ⟨u.1, by simp [faceCorners, h]⟩
      · exact ⟨v.1, by rw [← h]; simp [faceCorners]⟩
      · exact ⟨u.1, by simp [faceCorners, h]⟩
      · exact ⟨v.1, by rw [← h]; simp [faceCorners]⟩
    obtain ⟨z, hu, hv⟩ := h
    have hz : corner z ∈ region V := Or.inr ⟨z, ⟨u.1, hu, u.2⟩, rfl⟩
    exact (ih.tail ⟨coloringAdjacent_symm (corner_cell_adj hu), Or.inl ⟨_, u.2, rfl⟩, hz⟩).tail
      ⟨corner_cell_adj hv, hz, Or.inl ⟨_, v.2, rfl⟩⟩

private theorem near_cell (hu : u ∈ region V) :
    ∃ i : V, Reach (region V) u (cell i.1) ∧ Reach (region V) (cell i.1) u := by
  rcases hu with ⟨i, hi, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨⟨i, hi⟩, .refl, .refl⟩
  · have hm : corner z ∈ region V := Or.inr ⟨z, hz, rfl⟩
    obtain ⟨i, hiz, hi⟩ := hz
    have hn : cell i ∈ region V := Or.inl ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, .single ⟨corner_cell_adj hiz, hm, hn⟩,
      .single ⟨coloringAdjacent_symm (corner_cell_adj hiz), hn, hm⟩⟩

/-- We lift paths of adjacent cells to nearest-neighbour paths through
their common corners. -/
theorem region_connected (hc : (latticeGraph.induce V).Preconnected) (hv : V.Nonempty) :
    FiniteAlternating.VertexConnected (region V) := by
  obtain ⟨i, hi⟩ := hv
  refine ⟨⟨cell i, Or.inl ⟨i, hi, rfl⟩⟩, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, _⟩ := near_cell hx
  obtain ⟨v, _, hv⟩ := near_cell hy
  exact hu.trans ((centres_reach hc u v).trans hv)

end SquareIce.RaySpinka.SelectedZero
