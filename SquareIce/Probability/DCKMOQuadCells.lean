import SquareIce.Probability.DCKMOPrimalDomains
import SquareIce.Probability.DCKMOQuadSeparation
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option warningAsError true

/-!
# The square cells of a DCKMO domain

A primal vertex indexes the square formed by its four incident dual faces.
Each dual edge has at most two incident squares. Consequently the singly
incident edges of these squares are the boundary edges that enter the
complementary crossing argument of DCKMO Remark 3.2.
-/

open SquareIce Environment InfiniteVolume RaySpinka RaySpinkaGeneralHeight
open SimpleGraph

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The graph on the faces of the generated source domain. -/
def generatedFaceGraph (V : Set Lattice) : SimpleGraph (generatedFaceDomain V) where
  Adj u v := generatedFaceAdjacent V u.1 v.1
  symm.symm u v h := by
    obtain ⟨ha, p, hp, hq, hpV⟩ := h
    exact ⟨(show latticeGraph.Adj u.1 v.1 from ha).symm, p, hq, hp, hpV⟩
  loopless.irrefl u h := latticeGraph.loopless.irrefl u.1 h.1

/-- Two faces are joined when they share a corner and are diagonally
opposite, with a two-step walk in the generated domain. -/
def generatedFaceDiagonalGraph (V : Set Lattice) : SimpleGraph (generatedFaceDomain V) where
  Adj u v := SquareIce.DiagonalAdjacent u.1 v.1 ∧
    ∃ z, (generatedFaceGraph V).Adj u z ∧ (generatedFaceGraph V).Adj z v
  symm.symm u v h := by
    obtain ⟨hd, z, huz, hzv⟩ := h
    refine ⟨?_, z, hzv.symm, huz.symm⟩
    simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at hd ⊢
    omega
  loopless.irrefl u h := by
    have hd := h.1
    simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] at hd
    omega

private lemma adjacent_parity_ne {u v : Lattice} (h : ColoringAdjacent u v) :
    (u.1 + u.2) % 2 ≠ (v.1 + v.2) % 2 := by
  simp only [ColoringAdjacent, east, north, Prod.ext_iff] at h
  omega

private lemma corner_coordinate_bounds {u p : Lattice} (hp : p ∈ faceCorners u) :
    u.1 ≤ p.1 ∧ p.1 ≤ u.1 + 1 ∧ u.2 ≤ p.2 ∧ p.2 ≤ u.2 + 1 := by
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff, east, north, Prod.ext_iff] at hp
  omega

private lemma diagonal_share_corner {u v : Lattice} (h : SquareIce.DiagonalAdjacent u v) :
    ∃ p ∈ faceCorners u, p ∈ faceCorners v := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨north (east u), by simp [faceCorners], by simp [faceCorners, north, east]; rfl⟩
  · exact ⟨u, by simp [faceCorners], by simp [faceCorners, north, east]⟩
  · exact ⟨east u, by simp [faceCorners], by simp [faceCorners, north, east]⟩
  · exact ⟨north u, by simp [faceCorners], by simp [faceCorners, north, east]⟩

/-- The diagonal relation is the distance-two and shared-corner relation
in DCKMO's definition. The graph distance is in the generated domain. -/
theorem generatedFaceDiagonalGraph_adj_iff {V : Set Lattice} (u v : generatedFaceDomain V) :
    (generatedFaceDiagonalGraph V).Adj u v ↔
      (generatedFaceGraph V).edist u v = 2 ∧ ∃ p ∈ faceCorners u.1, p ∈ faceCorners v.1 := by
  constructor
  · rintro ⟨hd, w, huw, hwv⟩
    refine ⟨SimpleGraph.edist_eq_two_iff.mpr ⟨?_, ?_, ⟨w, huw, hwv.symm⟩⟩,
      diagonal_share_corner hd⟩
    · intro he
      subst v
      simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at hd
      omega
    · intro he
      have he' : ColoringAdjacent u.1 v.1 := he.1
      simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at hd
      simp only [ColoringAdjacent, east, north, Prod.ext_iff] at he'
      omega
  · rintro ⟨hd, p, hpu, hpv⟩
    obtain ⟨hne, _, w, huw, hvw⟩ := SimpleGraph.edist_eq_two_iff.mp hd
    have ht₁ := adjacent_parity_ne huw.1
    have ht₂ := adjacent_parity_ne hvw.1
    have hu := corner_coordinate_bounds hpu
    have hv := corner_coordinate_bounds hpv
    have hneq : ¬ (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) :=
      fun he => hne (Subtype.ext (Prod.ext he.1 he.2))
    refine ⟨?_, w, huw, hvw.symm⟩
    simp only [SquareIce.DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]
    omega
private abbrev sw (p : Lattice) : Lattice := (p.1 - 1, p.2 - 1)
private abbrev se (p : Lattice) : Lattice := (p.1, p.2 - 1)
private abbrev nw (p : Lattice) : Lattice := (p.1 - 1, p.2)

private lemma corner_sw (p : Lattice) : p ∈ faceCorners (sw p) := by
  have he : north (east (sw p)) = p := by ext <;> simp [north, east]
  simp [faceCorners, he]

private lemma corner_se (p : Lattice) : p ∈ faceCorners (se p) := by
  have he : north (se p) = p := by ext <;> simp [north]
  simp [faceCorners, he]

private lemma corner_nw (p : Lattice) : p ∈ faceCorners (nw p) := by
  have he : east (nw p) = p := by ext <;> simp [east]
  simp [faceCorners, he]

private lemma corner_ne (p : Lattice) : p ∈ faceCorners p := by simp [faceCorners]

private def faceSW (V : Set Lattice) (p : V) : generatedFaceDomain V :=
  ⟨sw p.1, p.1, corner_sw p.1, p.2⟩

private def faceSE (V : Set Lattice) (p : V) : generatedFaceDomain V :=
  ⟨se p.1, p.1, corner_se p.1, p.2⟩

private def faceNE (V : Set Lattice) (p : V) : generatedFaceDomain V :=
  ⟨p.1, p.1, corner_ne p.1, p.2⟩

private def faceNW (V : Set Lattice) (p : V) : generatedFaceDomain V :=
  ⟨nw p.1, p.1, corner_nw p.1, p.2⟩

private lemma cell_south (V : Set Lattice) (p : V) :
    (generatedFaceGraph V).Adj (faceSW V p) (faceSE V p) := by
  refine ⟨Or.inl ?_, p.1, corner_sw p.1, corner_se p.1, p.2⟩
  simp [faceSW, faceSE, east]

private lemma cell_east (V : Set Lattice) (p : V) :
    (generatedFaceGraph V).Adj (faceSE V p) (faceNE V p) := by
  refine ⟨Or.inr (Or.inr (Or.inl ?_)), p.1, corner_se p.1, corner_ne p.1, p.2⟩
  simp [faceSE, faceNE, north]

private lemma cell_north (V : Set Lattice) (p : V) :
    (generatedFaceGraph V).Adj (faceNE V p) (faceNW V p) := by
  refine ⟨Or.inr (Or.inl ?_), p.1, corner_ne p.1, corner_nw p.1, p.2⟩
  simp [faceNE, faceNW, east]

private lemma cell_west (V : Set Lattice) (p : V) :
    (generatedFaceGraph V).Adj (faceNW V p) (faceSW V p) := by
  refine ⟨Or.inr (Or.inr (Or.inr ?_)), p.1, corner_nw p.1, corner_sw p.1, p.2⟩
  simp [faceNW, faceSW, north]

/-- The four sides of the square around the primal vertex `p`. -/
def generatedFaceCell (V : Set Lattice) (p : V) :
    Σ u : generatedFaceDomain V, (generatedFaceGraph V).Walk u u :=
  ⟨faceSW V p, .cons (cell_south V p) (.cons (cell_east V p)
    (.cons (cell_north V p) (.cons (cell_west V p) .nil)))⟩

theorem generatedFaceCell_isTrail (V : Set Lattice) (p : V) :
    (generatedFaceCell V p).2.IsTrail := by
  constructor
  change [s(faceSW V p, faceSE V p), s(faceSE V p, faceNE V p),
    s(faceNE V p, faceNW V p), s(faceNW V p, faceSW V p)].Nodup
  simp [Subtype.ext_iff, faceSW, faceSE, faceNE, faceNW, Prod.ext_iff]
  omega

private abbrev cellEdges (p : Lattice) : Finset (Sym2 Lattice) :=
  {s(sw p, se p), s(se p, p), s(p, nw p), s(nw p, sw p)}

private lemma mem_cellEdges_of_mem_generatedFaceCell (V : Set Lattice) (p : V)
    {e : Sym2 (generatedFaceDomain V)} (he : e ∈ (generatedFaceCell V p).2.edges) :
    Sym2.map Subtype.val e ∈ cellEdges p.1 := by
  simp only [generatedFaceCell, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp [cellEdges, faceSW, faceSE, faceNE, faceNW]

private lemma mem_cellEdges_east (p u : Lattice) :
    s(u, east u) ∈ cellEdges p ↔ p = east u ∨ p = north (east u) := by
  simp only [cellEdges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, east, north,
    Prod.ext_iff]
  omega

private lemma mem_cellEdges_north (p u : Lattice) :
    s(u, north u) ∈ cellEdges p ↔ p = north u ∨ p = north (east u) := by
  simp only [cellEdges, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, east, north,
    Prod.ext_iff]
  omega

private lemma cellEdges_at_most_two {V : Set Lattice} [Fintype V]
    (e : Sym2 (generatedFaceDomain V)) :
    (Finset.univ.filter fun p : V => e ∈ (generatedFaceCell V p).2.edges).card ≤ 2 := by
  classical
  let I := Finset.univ.filter fun p : V => e ∈ (generatedFaceCell V p).2.edges
  change I.card ≤ 2
  by_cases hI : I.Nonempty
  · obtain ⟨p, hp⟩ := hI
    induction e using Sym2.ind with
    | h u v =>
      have hedge : (generatedFaceGraph V).Adj u v :=
        (generatedFaceCell V p).2.adj_of_mem_edges (Finset.mem_filter.mp hp).2
      have hl : ColoringAdjacent u.1 v.1 := hedge.1
      have hmem (q : V) (hq : q ∈ I) : s(u.1, v.1) ∈ cellEdges q.1 :=
        mem_cellEdges_of_mem_generatedFaceCell V q (Finset.mem_filter.mp hq).2
      have eastBound (z : Lattice) (hz : ∀ q ∈ I, s(z, east z) ∈ cellEdges q.1) :
          I.card ≤ 2 := by
        have hs : I.image Subtype.val ⊆ {east z, north (east z)} := by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (mem_cellEdges_east q.1 z).mp (hz q hq)
        rw [← Finset.card_image_of_injective I Subtype.val_injective]
        exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
      have northBound (z : Lattice) (hz : ∀ q ∈ I, s(z, north z) ∈ cellEdges q.1) :
          I.card ≤ 2 := by
        have hs : I.image Subtype.val ⊆ {north z, north (east z)} := by
          intro x hx
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (mem_cellEdges_north q.1 z).mp (hz q hq)
        rw [← Finset.card_image_of_injective I Subtype.val_injective]
        exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
      rcases hl with hh | hh | hh | hh
      · exact eastBound u.1 (fun q hq => hh ▸ hmem q hq)
      · exact eastBound v.1 (fun q hq => hh ▸ (Sym2.eq_swap ▸ hmem q hq))
      · exact northBound u.1 (fun q hq => hh ▸ hmem q hq)
      · exact northBound v.1 (fun q hq => hh ▸ (Sym2.eq_swap ▸ hmem q hq))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty]
    omega

/-- The outer sides of the cells, including the sides alongside any holes.
A source quad is specified by the simple boundary circuit of these sides. -/
def generatedFaceBoundaryEdges (V : Set Lattice) [Fintype V] :
    Finset (Sym2 (generatedFaceDomain V)) := by
  classical
  let sides := fun p : V => (generatedFaceCell V p).2.edges.toFinset
  exact (Finset.univ.biUnion sides).filter fun e => (Finset.univ.filter fun p => e ∈ sides p).card = 1

theorem oddIncidenceEdges_generatedFaceCell (V : Set Lattice) [Fintype V] :
    SquareIce.DCKMOQuadParity.oddIncidenceEdges (Finset.univ : Finset V)
      (fun p => (generatedFaceCell V p).2.edges.toFinset) = generatedFaceBoundaryEdges V := by
  classical
  ext e
  simp only [SquareIce.DCKMOQuadParity.oddIncidenceEdges, generatedFaceBoundaryEdges, Finset.mem_filter,
    Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and]
  have hb := cellEdges_at_most_two e
  refine and_congr_right fun _ => ?_
  omega

private theorem parity_ne_of_unit {a b : ℤ} (h : |a - b| = 1) : a % 2 ≠ b % 2 := by
  rw [abs_eq (show (0 : ℤ) ≤ 1 by norm_num)] at h
  omega

private lemma sw_ne_diagonal (V : Set Lattice) (p : V) :
    (generatedFaceDiagonalGraph V).Adj (faceSW V p) (faceNE V p) := by
  refine ⟨Or.inl ?_, faceSE V p, cell_south V p, cell_east V p⟩
  simp [faceSW, faceNE]

private lemma se_nw_diagonal (V : Set Lattice) (p : V) :
    (generatedFaceDiagonalGraph V).Adj (faceSE V p) (faceNW V p) := by
  refine ⟨Or.inr (Or.inr (Or.inr ?_)), faceNE V p, cell_east V p, cell_north V p⟩
  simp [faceSE, faceNW]

/-- Distinct vertices of equal height parity in one square are joined by
a diagonal whose two-step witness stays in that square. -/
theorem generatedFaceCell_sameParity (V : Set Lattice) (p : V)
    (h : generatedFaceDomain V → ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    {x y : generatedFaceDomain V}
    (hx : x ∈ (generatedFaceCell V p).2.support) (hy : y ∈ (generatedFaceCell V p).2.support)
    (hpar : h x % 2 = h y % 2) :
    x = y ∨ (generatedFaceDiagonalGraph V).Adj x y := by
  have hs := parity_ne_of_unit (hstep _ _ (cell_south V p))
  have he := parity_ne_of_unit (hstep _ _ (cell_east V p))
  have hn := parity_ne_of_unit (hstep _ _ (cell_north V p))
  have hw := parity_ne_of_unit (hstep _ _ (cell_west V p))
  simp only [generatedFaceCell, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl
          | exact Or.inr (sw_ne_diagonal V p)
          | exact Or.inr (sw_ne_diagonal V p).symm
          | exact Or.inr (se_nw_diagonal V p)
          | exact Or.inr (se_nw_diagonal V p).symm
          | exact False.elim (hs hpar)
          | exact False.elim (hs hpar.symm)
          | exact False.elim (he hpar)
          | exact False.elim (he hpar.symm)
          | exact False.elim (hn hpar)
          | exact False.elim (hn hpar.symm)
          | exact False.elim (hw hpar)
          | exact False.elim (hw hpar.symm)

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing

