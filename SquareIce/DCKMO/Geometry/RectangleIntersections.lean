import SquareIce.DCKMO.Geometry.RectangleWalkSeparation

/-!
# Intersections of crossings of overlapping rectangles

A walk crossing a band can be restricted to the band without adding
faces. Apply this to the two perpendicular walks in the overlap of
two of the four rectangles used in DCKMO Section 3.5.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOQuadParity

private theorem exists_vertex_on_level {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (f : V → ℤ) (hf : ∀ x y, G.Adj x y → f y ≤ f x + 1)
    (k : ℤ) (ha : f a ≤ k) (hb : k ≤ f b) : ∃ x ∈ p.support, f x = k := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, ha.antisymm hb⟩
  | @cons u v w h p ih =>
    by_cases he : f u = k
    · exact ⟨u, Walk.start_mem_support _, he⟩
    · have hv := hf u v h
      obtain ⟨x, hx, heq⟩ := ih (by omega) hb
      exact ⟨x, List.mem_cons_of_mem _ hx, heq⟩

/-- A walk with unit-size upward steps contains a subwalk between two
intermediate levels. All vertices of the subwalk lie between the levels. -/
theorem exists_walk_between_levels {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (f : V → ℤ) (hf : ∀ x y, G.Adj x y → f y ≤ f x + 1)
    {l r : ℤ} (hlr : l ≤ r) (ha : f a ≤ l) (hb : r ≤ f b) :
    ∃ u v : V, ∃ q : G.Walk u v,
      f u = l ∧ f v = r ∧ ∀ x ∈ q.support, x ∈ p.support ∧ f x ∈ Set.Icc l r := by
  classical
  let P (k : ℕ) := ∃ u v : V, ∃ q : G.Walk u v,
    f u = l ∧ f v = r ∧ q.length = k ∧ q.support ⊆ p.support
  have hex : ∃ k, P k := by
    obtain ⟨v, hv, hvr⟩ := exists_vertex_on_level p f hf r (ha.trans hlr) hb
    let q := p.takeUntil v hv
    obtain ⟨u, hu, hul⟩ := exists_vertex_on_level q f hf l ha (hlr.trans hvr.symm.le)
    exact ⟨_, u, v, q.dropUntil u hu, hul, hvr, rfl, fun _ hx =>
      p.support_takeUntil_subset_support hv (q.support_dropUntil_subset_support hu hx)⟩
  obtain ⟨u, v, q, hul, hvr, hlen, hq⟩ := Nat.find_spec hex
  refine ⟨u, v, q, hul, hvr, fun x hx => ⟨hq hx, ?_, ?_⟩⟩
  · by_contra! h
    let w := q.dropUntil x hx
    obtain ⟨y, hy, hyl⟩ := exists_vertex_on_level w f hf l h.le (hlr.trans hvr.symm.le)
    have hw : P (w.dropUntil y hy).length := ⟨y, v, w.dropUntil y hy, hyl, hvr, rfl,
      fun _ hz => hq (q.support_dropUntil_subset_support hx (w.support_dropUntil_subset_support hy hz))⟩
    have hne : x ≠ u := fun e => (ne_of_lt h) (e ▸ hul)
    have hlt := (w.length_dropUntil_le_length hy).trans_lt (Walk.length_dropUntil_lt_length hx hne)
    exact (not_lt_of_ge (Nat.find_min' hex hw)) (hlen ▸ hlt)
  · by_contra! h
    let w := q.takeUntil x hx
    obtain ⟨y, hy, hyr⟩ := exists_vertex_on_level w f hf r (hul.le.trans hlr) h.le
    have hw : P (w.takeUntil y hy).length := ⟨u, y, w.takeUntil y hy, hul, hyr, rfl,
      fun _ hz => hq (q.support_takeUntil_subset_support hx (w.support_takeUntil_subset_support hy hz))⟩
    have hne : x ≠ v := fun e => (ne_of_gt h) (e ▸ hvr)
    have hlt := (w.length_takeUntil_le_length hy).trans_lt (Walk.length_takeUntil_lt_length hx hne)
    exact (not_lt_of_ge (Nat.find_min' hex hw)) (hlen ▸ hlt)

/-- If the two walks span the whole overlap of a horizontal band and
a vertical band, they intersect inside that overlap. -/
theorem orthogonal_band_crossings_intersect {a b u v : Lattice} {l r s t : ℤ}
    (hlr : l ≤ r) (hst : s < t) (p : latticeGraph.Walk a b) (q : latticeGraph.Walk u v)
    (ha : a.2 ≤ s) (hb : t ≤ b.2) (hu : u.1 ≤ l) (hv : r ≤ v.1)
    (hp : ∀ x ∈ p.support, x.1 ∈ Set.Icc l r)
    (hq : ∀ x ∈ q.support, x.2 ∈ Set.Icc s t) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ Set.Icc l r ×ˢ Set.Icc s t := by
  classical
  have hnear (x y : Lattice) (hxy : latticeGraph.Adj x y) :
      y.1 ≤ x.1 + 1 ∧ y.2 ≤ x.2 + 1 := by
    change ColoringAdjacent x y at hxy
    simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hxy
    omega
  obtain ⟨a', b', p', ha', hb', hp'⟩ := exists_walk_between_levels p Prod.snd
    (fun _ _ h => (hnear _ _ h).2) hst.le ha hb
  obtain ⟨u', v', q', hu', hv', hq'⟩ := exists_walk_between_levels q Prod.fst
    (fun _ _ h => (hnear _ _ h).1) hlr hu hv
  obtain ⟨x, hx, hy⟩ := rectCrossings_intersect hst p'.bypass p'.bypass_isPath.isTrail q' ha' hb' hu' hv'
    (fun y hy => let h := hp' y (p'.support_bypass_subset_support hy); ⟨hp y h.1, h.2⟩)
    (fun y hy => let h := hq' y hy; ⟨h.2, hq y h.1⟩)
  exact ⟨x, (hp' x (p'.support_bypass_subset_support hx)).1, (hq' x hy).1,
    (hq' x hy).2, (hp' x (p'.support_bypass_subset_support hx)).2⟩

end SquareIce.DCKMOQuadParity
