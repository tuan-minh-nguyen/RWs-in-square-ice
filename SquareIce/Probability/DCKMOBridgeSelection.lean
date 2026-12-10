import SquareIce.Probability.DCKMOSlitSelection
import SquareIce.Probability.DCKMOBridgeGeometry

/-!
# Extremal selections with interior slits

The entrance set retains the slit faces that meet the height
threshold. These sets are determined by the horizontal rows, which
are among the faces retained when the region between the paths is
resampled.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The slit positions that can serve as endpoints of the crossing
on the specified row. -/
def stripBridgeEntrances (l r : ℤ) (I : Set ℤ) (h : Lattice → ℤ) (k y : ℤ) : Set ℤ :=
  {x | x ∈ I ∧ x ∈ Set.Ioo l r ∧ h (x, y) ≤ k}

theorem stripBridgeEntrances_eq {l r : ℤ} {I : Set ℤ} {h g : Lattice → ℤ} {k y : ℤ}
    (hh : ∀ x : ℤ, h (x, y) = g (x, y)) :
    stripBridgeEntrances l r I h k y = stripBridgeEntrances l r I g k y := by
  ext x
  change (_ ∧ _ ∧ h (x, y) ≤ k) ↔ (_ ∧ _ ∧ g (x, y) ≤ k)
  rw [hh x]

/-- The left extremum exists for a clipped crossing in the open
window, with the two endpoint constraints imposed on its height. -/
theorem exists_leftmost_bridgePath {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (p : ClippedStripCrossing n)
    (h₀ : p.start.1 ∈ I) (h₁ : p.finish.1 ∈ I)
    (hp : ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioo l r ∧ h x ≤ k) :
    ∃ P, IsLeftmostStripCrossing l r n
      (stripBridgeEntrances l r I h k 0) (stripBridgeEntrances l r I h k n) h k P := by
  obtain ⟨hl, hhl⟩ := hp p.start p.walk.start_mem_support
  obtain ⟨hr, hhr⟩ := hp p.finish p.walk.end_mem_support
  apply ExistsUnique.exists
  apply existsUnique_leftmostStripCrossing hlr hn
  refine ⟨p.start, p.finish, p.walk, p.start_row, ⟨h₀, hl, ?_⟩,
    p.finish_row, ⟨h₁, hr, ?_⟩, p.isPath, ?_, p.bottom, p.top⟩
  · exact (show (p.start.1, 0) = p.start from Prod.ext rfl p.start_row.symm).symm ▸ hhl
  · exact (show (p.finish.1, (n : ℤ)) = p.finish from Prod.ext rfl p.finish_row.symm).symm ▸ hhr
  · intro x hx
    exact ⟨⟨⟨(hp x hx).1.1.le, (hp x hx).1.2⟩, p.rows x hx⟩, (hp x hx).2⟩

/-- The corresponding right extremum uses the reflected strip. -/
theorem exists_rightmost_bridgePath {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (p : ClippedStripCrossing n)
    (h₀ : p.start.1 ∈ I) (h₁ : p.finish.1 ∈ I)
    (hp : ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioo l r ∧ h x ≤ k) :
    ∃ P, IsRightmostStripCrossing l r n
      (stripBridgeEntrances l r I h k 0) (stripBridgeEntrances l r I h k n) h k P := by
  obtain ⟨hl, hhl⟩ := hp p.start p.walk.start_mem_support
  obtain ⟨hr, hhr⟩ := hp p.finish p.walk.end_mem_support
  refine exists_rightmost_of_clipped hlr hn p ⟨h₀, hl, ?_⟩ ⟨h₁, hr, ?_⟩ ?_
  · exact (show (p.start.1, 0) = p.start from Prod.ext rfl p.start_row.symm).symm ▸ hhl
  · exact (show (p.finish.1, (n : ℤ)) = p.finish from Prod.ext rfl p.finish_row.symm).symm ▸ hhr
  · intro x hx
    exact ⟨⟨(hp x hx).1.1, (hp x hx).1.2.le⟩, (hp x hx).2⟩

/-- The selected pair depends only on the exterior and the boundary
of a generated region on the resampling side of both paths. -/
theorem bridgePath_extrema_congr_of_agree {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    (I J : Set ℤ) {h g : Lattice → ℤ} {k : ℤ}
    (P : latticeGraph.Walk (r, 0) (r, (n : ℤ))) (Q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ)))
    {V : Set Lattice} (hrows : ∀ x ∈ generatedFaceDomain V, 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ))
    (hV : V ⊆ latticeCycleInterior (P.append (stripRightClosingArc r n)))
    (hR : verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (Q.append (stripRightClosingArc (-l) n)))
    (hObs : ∀ x, ¬ faceCorners x ⊆ V → h x = g x) :
    (IsLeftmostStripCrossing l r n (stripBridgeEntrances l r I h k 0)
        (stripBridgeEntrances l r I h k n) h k P ∧
      IsRightmostStripCrossing l r n (stripBridgeEntrances l r J h k 0)
        (stripBridgeEntrances l r J h k n) h k Q) ↔
    (IsLeftmostStripCrossing l r n (stripBridgeEntrances l r I g k 0)
        (stripBridgeEntrances l r I g k n) g k P ∧
      IsRightmostStripCrossing l r n (stripBridgeEntrances l r J g k 0)
        (stripBridgeEntrances l r J g k n) g k Q) := by
  have hfix (x : Lattice) (hx : x.2 = 0 ∨ x.2 = (n : ℤ)) : h x = g x := by
    apply hObs x
    intro h
    let X : generatedFaceDomain V := ⟨x, x, by simp [faceCorners], h (by simp [faceCorners])⟩
    exact (mem_generatedFaceBoundary_of_extremal_row hrows X hx) h
  have h₀ (x : ℤ) : h (x, 0) = g (x, 0) := hfix _ (Or.inl rfl)
  have h₁ (x : ℤ) : h (x, (n : ℤ)) = g (x, (n : ℤ)) := hfix _ (Or.inr rfl)
  rw [stripBridgeEntrances_eq h₀, stripBridgeEntrances_eq h₁,
    stripBridgeEntrances_eq h₀, stripBridgeEntrances_eq h₁]
  exact and_congr (isLeftmostStripCrossing_congr_of_agree hlr hn hV hObs)
    (isRightmostStripCrossing_congr_of_agree hlr hn hR hObs)

/-- A walk in the given domain joining the two prescribed intervals on
row zero. -/
def StripBridgeIn (D : Set Lattice) (I J : Set ℤ) (h : Lattice → ℤ) (b : ℤ) : Prop :=
  ∃ a d : Lattice, ∃ p : latticeGraph.Walk a d,
    a.2 = 0 ∧ d.2 = 0 ∧ a.1 ∈ I ∧ d.1 ∈ J ∧
    ∀ x ∈ p.support, x ∈ D ∧ b ≤ h x

/-- A bridge restricted to a finite observation rectangle. -/
abbrev StripBridge (l r : ℤ) (n : ℕ) := StripBridgeIn (stripRectangle l r n)

/-- A bridge touching the two high paths connects their bottom
endpoints by following the initial portions of the paths. -/
theorem stripBridge_of_connecting_walk {l r : ℤ} {n : ℕ} {I J : Set ℤ} {h : Lattice → ℤ} {b : ℤ}
    (p q : ClippedStripCrossing n) (hp : p.start.1 ∈ I) (hq : q.start.1 ∈ J)
    (hP : ∀ x ∈ p.walk.support, x ∈ stripRectangle l r n ∧ b ≤ h x)
    (hQ : ∀ x ∈ q.walk.support, x ∈ stripRectangle l r n ∧ b ≤ h x)
    {x y : Lattice} (hx : x ∈ p.walk.support) (hy : y ∈ q.walk.support) (w : latticeGraph.Walk x y)
    (hw : ∀ z ∈ w.support, z ∈ stripRectangle l r n ∧ b ≤ h z) :
    StripBridge l r n I J h b := by
  classical
  refine ⟨p.start, q.start, (p.walk.takeUntil x hx).append (w.append (q.walk.takeUntil y hy).reverse),
    p.start_row, q.start_row, hp, hq, ?_⟩
  intro z hz
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  rcases hz with hz | hz | hz
  · exact hP z (p.walk.support_takeUntil_subset_support hx hz)
  · exact hw z hz
  · exact hQ z (q.walk.support_takeUntil_subset_support hy hz)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
