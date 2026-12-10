import SquareIce.Probability.DCKMOFiniteSideComparison
import SquareIce.Probability.DCKMOSideCrossingDomain

/-!
# Extremal low paths in the side squares

We restrict the low vertices to the two separated side squares
while keeping a common strip rectangle for the extremal paths.
The region between their clipped portions has a boundary determined
by the selected walks and the fixed rows.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- Use the given height in the two side intervals. Between and beyond
the intervals every face is above the low crossing threshold. -/
def sideCrossingHeight (a b : ℤ) (n : ℕ) (h : Lattice → ℤ) (k : ℤ) (x : Lattice) : ℤ := by
  classical
  exact if x.1 ∈ Set.Icc (a - (n : ℤ)) a ∪ Set.Icc b (b + (n : ℤ)) then h x else k + 1

private theorem sideCrossingHeight_le_iff {a b k : ℤ} {n : ℕ} {h : Lattice → ℤ} {x : Lattice} :
    sideCrossingHeight a b n h k x ≤ k ↔
      (x.1 ∈ Set.Icc (a - (n : ℤ)) a ∪ Set.Icc b (b + (n : ℤ))) ∧ h x ≤ k := by
  classical
  unfold sideCrossingHeight
  split <;> rename_i hmem <;> simp [hmem, not_le_of_gt (lt_add_one k)]

private theorem lowSidePath_left {a b k : ℤ} {n : ℕ} (hab : a + 1 < b)
    {h : Lattice → ℤ} (p : ClippedStripCrossing n) (h₀ : p.start.1 ≤ a)
    (hp : ∀ x ∈ p.walk.support, sideCrossingHeight a b n h k x ≤ k) :
    ∀ x ∈ p.walk.support, x.1 ∈ Set.Icc (a - (n : ℤ)) a := by
  classical
  intro x hx
  rcases (sideCrossingHeight_le_iff.mp (hp x hx)).1 with he | he
  · exact he
  · obtain ⟨y, hy, hy₁⟩ := exists_vertex_on_vertical_line (p.walk.takeUntil x hx) (a + 1)
      (by omega) (by have := he.1; omega)
    rcases (sideCrossingHeight_le_iff.mp (hp y (p.walk.support_takeUntil_subset_support hx hy))).1 with hl | hr
    · have := hl.2
      omega
    · have := hr.1
      omega

private theorem lowSidePath_right {a b k : ℤ} {n : ℕ} (hab : a + 1 < b)
    {h : Lattice → ℤ} (p : ClippedStripCrossing n) (h₀ : b ≤ p.start.1)
    (hp : ∀ x ∈ p.walk.support, sideCrossingHeight a b n h k x ≤ k) :
    ∀ x ∈ p.walk.support, x.1 ∈ Set.Icc b (b + (n : ℤ)) := by
  classical
  intro x hx
  rcases (sideCrossingHeight_le_iff.mp (hp x hx)).1 with he | he
  · let w := (p.walk.takeUntil x hx).reverse
    obtain ⟨y, hy, hy₁⟩ := exists_vertex_on_vertical_line w (a + 1)
      (by have := he.2; omega) (by omega)
    have hy' : y ∈ (p.walk.takeUntil x hx).support := by
      simpa only [w, Walk.support_reverse, List.mem_reverse] using hy
    rcases (sideCrossingHeight_le_iff.mp (hp y (p.walk.support_takeUntil_subset_support hx hy'))).1 with hl | hr
    · have := hl.2
      omega
    · have := hr.1
      omega
  · exact he

/-- An ordinary low side crossing has a simple portion with exactly
one contact with each of the two fixed rows. -/
theorem exists_clipped_sideCrossing {E : Set Lattice} {a b k : ℤ} {n : ℕ}
    (hDE : stripRectangle a b n ⊆ E) (h : E → ℤ) (hcross : stripVerticalLowCrossing a b n h k) :
    ∃ p : ClippedStripCrossing n, ∀ x ∈ p.walk.support,
      x.1 ∈ Set.Icc a b ∧ heightOnLattice h x ≤ k := by
  have h' := (faceCrossing_iff_restrict hDE Prod.snd (n : ℤ) 0 _).mp hcross
  obtain ⟨u, hu, v, hv, p, hp⟩ := exists_lattice_walk_of_planarCrossing h'
  let q := p.reverse.bypass
  obtain ⟨s, t, w, hs, ht, hwp, hsub, _, hbot, htop⟩ :=
    exists_clipped_stripCrossing q p.reverse.bypass_isPath (show v.1.2 = 0 from hv)
      (show u.1.2 = (n : ℤ) from hu)
  have hw (x : Lattice) (hx : x ∈ w.support) := hp x (by
    have hy := p.reverse.support_bypass_subset_support (hsub hx)
    simpa only [Walk.support_reverse, List.mem_reverse] using hy)
  refine ⟨⟨s, t, w, hs, ht, hwp, fun x hx => ?_, hbot, htop⟩, fun x hx => ?_⟩
  · obtain ⟨y, rfl, _, _⟩ := hw x hx
    exact y.2.2
  · obtain ⟨y, rfl, _, hy⟩ := hw x hx
    exact ⟨y.2.1, by
      change heightOnLattice h (Set.inclusion hDE y).1 ≤ k
      rw [heightOnLattice_apply]
      exact hy⟩

/-- The leftmost and rightmost low crossings are taken in a common
window one column wider on each side than the two side squares. -/
theorem exists_extremal_sideCrossings {E : Set Lattice} {a b k : ℤ} {n : ℕ}
    (hn : 1 < n) (hab : a < b) (hDE : stripRectangle (a - n) (b + n) n ⊆ E) (h : E → ℤ)
    (hL : stripVerticalLowCrossing (a - n) a n h k) (hR : stripVerticalLowCrossing b (b + n) n h k) :
    let l := a - (n : ℤ) - 1
    let r := b + (n : ℤ) + 1
    let I := Set.Icc (a - (n : ℤ)) a
    let J := Set.Icc b (b + (n : ℤ))
    let H := sideCrossingHeight a b n (heightOnLattice h) k
    ∃ P Q, IsLeftmostStripCrossing l r n I I H k P ∧ IsRightmostStripCrossing l r n J J H k Q := by
  intro l r I J H
  have hlr : l < r := by dsimp only [l, r]; omega
  obtain ⟨p, hp⟩ := exists_clipped_sideCrossing ((stripRectangle_subset n le_rfl (by omega)).trans hDE) h hL
  obtain ⟨q, hq⟩ := exists_clipped_sideCrossing ((stripRectangle_subset n (by omega) le_rfl).trans hDE) h hR
  have hpl : StripLowCrossing l r n I I H k := by
    refine ⟨p.start, p.finish, p.walk, p.start_row, (hp _ p.walk.start_mem_support).1, p.finish_row,
      (hp _ p.walk.end_mem_support).1, p.isPath, fun x hx => ?_, p.bottom, p.top⟩
    obtain ⟨⟨hlo, hhi⟩, hk⟩ := hp x hx
    exact ⟨⟨⟨by dsimp only [l]; omega, by dsimp only [r]; omega⟩, p.rows x hx⟩,
      sideCrossingHeight_le_iff.mpr ⟨Or.inl ⟨hlo, hhi⟩, hk⟩⟩
  have hqr : StripLowCrossing (l + 1) r n J J H k := by
    refine ⟨q.start, q.finish, q.walk, q.start_row, (hq _ q.walk.start_mem_support).1, q.finish_row,
      (hq _ q.walk.end_mem_support).1, q.isPath, fun x hx => ?_, q.bottom, q.top⟩
    obtain ⟨⟨hlo, hhi⟩, hk⟩ := hq x hx
    exact ⟨⟨⟨by dsimp only [l]; omega, by dsimp only [r]; omega⟩, q.rows x hx⟩,
      sideCrossingHeight_le_iff.mpr ⟨Or.inr ⟨hlo, hhi⟩, hk⟩⟩
  obtain ⟨P, hP, _⟩ := existsUnique_leftmostStripCrossing hlr hn hpl
  obtain ⟨Q, hQ, _⟩ := existsUnique_rightmostStripCrossing hlr hn hqr
  exact ⟨P, Q, hP, hQ⟩

/-- The domain between the two clipped portions depends only on the
selected walks. Every realization selecting that pair has a capped
boundary on this domain. -/
theorem exists_domain_of_extremal_sideCrossings {a b k : ℤ} {n : ℕ} (hn : 1 < n) (hab : a + 1 < b) :
    let l := a - (n : ℤ) - 1
    let r := b + (n : ℤ) + 1
    let I := Set.Icc (a - (n : ℤ)) a
    let J := Set.Icc b (b + (n : ℤ))
    let H (h : Lattice → ℤ) := sideCrossingHeight a b n h k
    let RowsLow (h : Lattice → ℤ) := ∀ x : Lattice, x.2 = 0 ∨ x.2 = (n : ℤ) → h x ≤ k
    let Selected (P : latticeGraph.Walk (r, 0) (r, (n : ℤ)))
        (Q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))) (h : Lattice → ℤ) :=
      IsLeftmostStripCrossing l r n I I (H h) k P ∧ IsRightmostStripCrossing l r n J J (H h) k Q
    ∀ P Q h, RowsLow h → Selected P Q h → ∃ V : Set Lattice,
      V.Finite ∧ stripRectangle a b n ⊆ generatedFaceDomain V ∧
      generatedFaceDomain V ⊆ stripRectangle (a - n) (b + n) n ∧
      V ⊆ latticeCycleInterior (P.append (stripRightClosingArc r n)) ∧
      verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (Q.append (stripRightClosingArc (-l) n)) ∧
      ∀ g, RowsLow g → Selected P Q g → ∀ x ∈ generatedFaceBoundary V, g x.1 ≤ k := by
  intro l r I J H RowsLow Selected P Q h hrows hsel
  have hI (g : Lattice → ℤ) (hg : RowsLow g) (y : ℤ) (hy : y = 0 ∨ y = (n : ℤ)) :
      ∀ x ∈ I, x < r ∧ H g (x, y) ≤ k := by
    intro x hx
    exact ⟨by have := hx.2; dsimp only [r]; omega,
      sideCrossingHeight_le_iff.mpr ⟨Or.inl hx, hg (x, y) hy⟩⟩
  have hJ (g : Lattice → ℤ) (hg : RowsLow g) (y : ℤ) (hy : y = 0 ∨ y = (n : ℤ)) :
      ∀ x ∈ J, l < x ∧ H g (x, y) ≤ k := by
    intro x hx
    exact ⟨by have := hx.1; dsimp only [l]; omega,
      sideCrossingHeight_le_iff.mpr ⟨Or.inr hx, hg (x, y) hy⟩⟩
  obtain ⟨p, hp⟩ := exists_clipped_portion_of_leftmost hn hsel.1
  obtain ⟨q, hq⟩ := exists_clipped_portion_of_rightmost hn hsel.2
  have hp' (g : Lattice → ℤ) (hg : RowsLow g) (hs : Selected P Q g) :=
    hp (H g) (hI g hg 0 (Or.inl rfl)) (hI g hg n (Or.inr rfl)) hs.1
  have hq' (g : Lattice → ℤ) (hg : RowsLow g) (hs : Selected P Q g) :=
    hq (H g) (hJ g hg 0 (Or.inl rfl)) (hJ g hg n (Or.inr rfl)) hs.2
  have hpl := lowSidePath_left hab p (hp' h hrows hsel).1.2
    (fun x hx => ((hp' h hrows hsel).2.2 x hx).2)
  have hqr := lowSidePath_right hab q (hq' h hrows hsel).1.1
    (fun x hx => ((hq' h hrows hsel).2.2 x hx).2)
  obtain ⟨hs, ht, hcycle, hc, hbox⟩ := exists_sideCrossingDomain (by omega) (by omega : a < b) p q hpl hqr
  let w := p.betweenCycle q hs.le ht
  let V := latticeCycleInterior w
  have hd : p.walk.support.Disjoint q.walk.support := by
    rw [List.disjoint_left]
    intro x hx hy
    have := (hpl x hx).2
    have := (hqr x hy).1
    omega
  have hlr : l < r := by dsimp only [l, r]; omega
  obtain ⟨hVL, hVR, _⟩ := betweenCycle_subset_selected_domains hlr hn hsel.1 hsel.2
    p q hs ht hd (hp' h hrows hsel) (hq' h hrows hsel)
  refine ⟨V, latticeCycleInterior_finite w, hc, hbox, hVL, hVR, ?_⟩
  intro g hg hs' x hx
  rcases stripBetween_boundary_cases p.walk q.walk hs.le ht (p.start_row.trans q.start_row.symm)
      (p.finish_row.trans q.finish_row.symm) hcycle x hx with (hp | hq) | hb | ht'
  · exact (sideCrossingHeight_le_iff.mp ((hp' g hg hs').2.2 x.1 hp).2).2
  · exact (sideCrossingHeight_le_iff.mp ((hq' g hg hs').2.2 x.1 hq).2).2
  · exact hg x.1 (Or.inl (hb.2.trans p.start_row))
  · exact hg x.1 (Or.inr (ht'.2.trans p.finish_row))

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
