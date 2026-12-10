import SquareIce.Probability.DCKMOSlitObservation
import SquareIce.Probability.DCKMOQuadCrossings

/-!
# Generated rectangles and their complementary crossings

The boundary circuit of a lattice rectangle encloses exactly its
rectangular set of primal cells. The generated quad admits a low
vertical crossing whenever there is no high horizontal crossing.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.HeightRSW SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The straight vertical crossing of a lattice rectangle at one column. -/
def stripColumnCrossing (l : ℤ) {n : ℕ} (hn : 1 < n) : ClippedStripCrossing n where
  start := (l, 0)
  finish := (l, n)
  walk := (stripRightClosingArc l n).reverse
  start_row := rfl
  finish_row := rfl
  isPath := ((Walk.isPath_reverse_iff _).mpr
    (stripRightClosingArc_rectangular (show l - 1 < l by omega) hn).isPath)
  rows x hx := ((mem_stripRightClosingArc_support x).mp (by simpa using hx)).2
  bottom x hx hrow := Prod.ext ((mem_stripRightClosingArc_support x).mp (by simpa using hx)).1 hrow
  top x hx hrow := Prod.ext ((mem_stripRightClosingArc_support x).mp (by simpa using hx)).1 hrow

theorem stripColumnCrossing_support (l : ℤ) {n : ℕ} (hn : 1 < n) (x : Lattice) :
    x ∈ (stripColumnCrossing l hn).walk.support ↔ x.1 = l ∧ x.2 ∈ Set.Icc (0 : ℤ) n := by
  rw [stripColumnCrossing, Walk.support_reverse, List.mem_reverse, mem_stripRightClosingArc_support]

private theorem stripColumnCrossing_rayParity (l : ℤ) {n : ℕ} (hn : 1 < n) (x : Lattice) :
    latticeWalkRayParity (stripColumnCrossing l hn).walk x =
      if l < x.1 ∧ 0 < x.2 ∧ x.2 ≤ n then 1 else 0 := by
  by_cases hx : l < x.1
  · rw [latticeWalkRayParity_at_right _ _ (fun u hu => ((stripColumnCrossing_support l hn u).mp hu).1 ▸ hx)]
    change ((if (0 : ℤ) < x.2 then 1 else 0) + (if (n : ℤ) < x.2 then 1 else 0) : ZMod 2) = _
    by_cases hy : 0 < x.2
    · by_cases hz : (n : ℤ) < x.2
      · rw [if_pos hy, if_pos hz, if_neg (fun h => not_le_of_gt hz h.2.2), add_self_eq_zero]
      · rw [if_pos hy, if_neg hz, if_pos ⟨hx, hy, le_of_not_gt hz⟩, add_zero]
    · have hny : ¬ (n : ℤ) < x.2 := by omega
      rw [if_neg hy, if_neg hny, if_neg (fun h => hy h.2.1), add_zero]
  · rw [latticeWalkRayParity_eq_zero_of_left _ _
      (fun u hu => ((stripColumnCrossing_support l hn u).mp hu).1 ▸ le_of_not_gt hx),
      if_neg (fun h => hx h.1)]

/-- The cycle formed by the four sides of a rectangle. -/
def rectangleBoundaryWalk (l r : ℤ) {n : ℕ} (hn : 1 < n) (hlr : l < r) : latticeGraph.Walk (l, 0) (l, 0) :=
  (stripColumnCrossing l hn).betweenCycle (stripColumnCrossing r hn)
    hlr.le hlr.le

theorem rectangleBoundaryWalk_isCycle (l r : ℤ) {n : ℕ} (hn : 1 < n) (hlr : l < r) :
    (rectangleBoundaryWalk l r hn hlr).IsCycle := by
  unfold rectangleBoundaryWalk
  apply ClippedStripCrossing.betweenCycle_isCycle (by omega : 0 < n) hlr
  rw [List.disjoint_left]
  intro x hL hR
  have hl := ((stripColumnCrossing_support l hn x).mp hL).1
  have hr := ((stripColumnCrossing_support r hn x).mp hR).1
  omega

theorem rectangleBoundaryWalk_interior (l r : ℤ) {n : ℕ} (hn : 1 < n) (hlr : l < r) :
    latticeCycleInterior (rectangleBoundaryWalk l r hn hlr) = rectangularPrimalCells l r 0 n := by
  ext x
  let p : latticeGraph.Walk (l, 0) (l, (n : ℤ)) := (stripColumnCrossing l hn).walk
  let q : latticeGraph.Walk (r, 0) (r, (n : ℤ)) :=
    (stripColumnCrossing r hn).walk
  have hpar := stripBetweenCycle_rayParity p q hlr.le
    hlr.le rfl rfl x
  change latticeCycleInteriorParity (rectangleBoundaryWalk l r hn hlr) x = _ at hpar
  simp only [latticeCycleInterior, rectangularPrimalCells, Set.mem_ofPred_eq,
    Set.mem_prod, Set.mem_Ioc, and_assoc]
  rw [hpar, show latticeWalkRayParity p x = _ from stripColumnCrossing_rayParity l hn x,
    show latticeWalkRayParity q x = _ from stripColumnCrossing_rayParity r hn x]
  by_cases hL : l < x.1 ∧ 0 < x.2 ∧ x.2 ≤ n
  · by_cases hR : r < x.1 ∧ 0 < x.2 ∧ x.2 ≤ n
    · rw [if_pos hL, if_pos hR, add_self_eq_zero]
      exact iff_of_false zero_ne_one (fun h => not_le_of_gt hR.1 h.2.1)
    · rw [if_pos hL, if_neg hR, add_zero]
      exact iff_of_true rfl ⟨hL.1, le_of_not_gt (fun h => hR ⟨h, hL.2⟩), hL.2⟩
  · have hR : ¬ (r < x.1 ∧ 0 < x.2 ∧ x.2 ≤ n) := fun h =>
      hL ⟨by omega, h.2⟩
    rw [if_neg hL, if_neg hR, add_zero]
    exact iff_of_false zero_ne_one (fun h => hL ⟨h.1, h.2.2⟩)


/-- The faces of the generated rectangle include its four boundary sides. -/
theorem generatedFaceDomain_rectangle_eq {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 0 < n) :
    generatedFaceDomain (rectangularPrimalCells l r 0 n) = stripRectangle l r n := by
  ext x
  constructor
  · rintro ⟨p, hp, h⟩
    simp only [rectangularPrimalCells, Set.mem_prod, Set.mem_Ioc] at h
    change (l ≤ x.1 ∧ x.1 ≤ r) ∧ (0 ≤ x.2 ∧ x.2 ≤ (n : ℤ))
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (try dsimp only [east, north] at h) <;> omega
  · intro hx
    change (l ≤ x.1 ∧ x.1 ≤ r) ∧ (0 ≤ x.2 ∧ x.2 ≤ (n : ℤ)) at hx
    by_cases hleft : x.1 = l <;> by_cases hbottom : x.2 = 0
    · refine ⟨north (east x), by simp [faceCorners], ?_⟩
      change (l < x.1 + 1 ∧ x.1 + 1 ≤ r) ∧ (0 < x.2 + 1 ∧ x.2 + 1 ≤ (n : ℤ))
      omega
    · refine ⟨east x, by simp [faceCorners], ?_⟩
      change (l < x.1 + 1 ∧ x.1 + 1 ≤ r) ∧ (0 < x.2 ∧ x.2 ≤ (n : ℤ))
      omega
    · refine ⟨north x, by simp [faceCorners], ?_⟩
      change (l < x.1 ∧ x.1 ≤ r) ∧ (0 < x.2 + 1 ∧ x.2 + 1 ≤ (n : ℤ))
      omega
    · refine ⟨x, by simp [faceCorners], ?_⟩
      change (l < x.1 ∧ x.1 ≤ r) ∧ (0 < x.2 ∧ x.2 ≤ (n : ℤ))
      omega

private theorem faceCorners_subset_rectangularPrimalCells_iff {l r : ℤ} {n : ℕ}
    (x : Lattice) : faceCorners x ⊆ rectangularPrimalCells l r 0 n ↔
      (l < x.1 ∧ x.1 < r) ∧ 0 < x.2 ∧ x.2 < (n : ℤ) := by
  constructor
  · intro h
    have ha := h (show x ∈ faceCorners x by simp [faceCorners])
    have hb := h (show north (east x) ∈ faceCorners x by simp [faceCorners])
    change (l < x.1 ∧ x.1 ≤ r) ∧ (0 < x.2 ∧ x.2 ≤ (n : ℤ)) at ha
    change (l < x.1 + 1 ∧ x.1 + 1 ≤ r) ∧ (0 < x.2 + 1 ∧ x.2 + 1 ≤ (n : ℤ)) at hb
    omega
  · intro hx p hp
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [rectangularPrimalCells, Set.mem_prod, Set.mem_Ioc, east, north] <;> omega

theorem generatedFaceBoundary_rectangle_iff {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 0 < n)
    (x : generatedFaceDomain (rectangularPrimalCells l r 0 n)) :
    x ∈ generatedFaceBoundary _ ↔ x.1.1 = l ∨ x.1.1 = r ∨ x.1.2 = 0 ∨ x.1.2 = (n : ℤ) := by
  have hx := (le_of_eq (generatedFaceDomain_rectangle_eq hlr hn)) x.2
  change (l ≤ x.1.1 ∧ x.1.1 ≤ r) ∧ (0 ≤ x.1.2 ∧ x.1.2 ≤ (n : ℤ)) at hx
  change ¬ (faceCorners x.1 ⊆ rectangularPrimalCells l r 0 n) ↔ _
  rw [faceCorners_subset_rectangularPrimalCells_iff]
  omega

theorem rectangleBoundaryWalk_edges (l r : ℤ) {n : ℕ} (hn : 1 < n) (hlr : l < r) :
    (rectangleBoundaryWalk l r hn hlr).edges.toFinset =
      ambientGeneratedFaceBoundaryEdges (rectangularPrimalCells l r 0 n) := by
  classical
  let w := rectangleBoundaryWalk l r hn hlr
  let V := latticeCycleInterior w
  let _ : Fintype V := (latticeCycleInterior_finite w).fintype
  have hV : V = rectangularPrimalCells l r 0 n := rectangleBoundaryWalk_interior l r hn hlr
  have h := (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior w
    (rectangleBoundaryWalk_isCycle l r hn hlr).isTrail).symm
  have hinvariant {A B : Set Lattice} [a : Fintype A] [b : Fintype B] (he : A = B) :
      ambientGeneratedFaceBoundaryEdges A = ambientGeneratedFaceBoundaryEdges B := by
    subst B
    cases Subsingleton.elim a b
    rfl
  exact h.trans (hinvariant hV)

/-- Absence of an ordinary left-to-right high crossing forces a
top-to-bottom low crossing at the same threshold. -/
theorem rectangle_vertical_low_of_no_horizontal_high (l r : ℤ) {n : ℕ}
    (hn : 1 < n) (hlr : l < r)
    (h : generatedFaceDomain (rectangularPrimalCells l r 0 n) → ℤ) (k : ℤ)
    (hstep : ∀ x y, ColoringAdjacent x.1 y.1 → |h x - h y| = 1)
    (hhigh : ¬ Crossing Set.univ {x | x.1.1 = l} {x | x.1.1 = r}
      (planarGraph (generatedFaceDomain (rectangularPrimalCells l r 0 n))).Adj (fun x => k ≤ h x)) :
    Crossing Set.univ {x | x.1.2 = (n : ℤ)} {x | x.1.2 = 0}
      (planarGraph (generatedFaceDomain (rectangularPrimalCells l r 0 n))).Adj (fun x => h x ≤ k) := by
  let W := rectangularPrimalCells l r 0 n
  let ab : latticeGraph.Walk (l, (0 : ℤ)) (l, (n : ℤ)) := (stripColumnCrossing l hn).walk
  let bc := stripRowPath (a := (l, (n : ℤ))) (b := (r, (n : ℤ))) hlr.le rfl
  let cd : latticeGraph.Walk (r, (n : ℤ)) (r, (0 : ℤ)) := (stripColumnCrossing r hn).walk.reverse
  let da := (stripRowPath (a := (l, (0 : ℤ))) (b := (r, (0 : ℤ))) hlr.le rfl).reverse
  have hrect : ab.append (bc.append (cd.append da)) = rectangleBoundaryWalk l r hn hlr :=
    Walk.append_assoc ab bc (cd.append da)
  have hhigh' : ¬ Crossing Set.univ {x : generatedFaceDomain W | x.1 ∈ ab.support}
      {x | x.1 ∈ cd.support} (generatedFaceGraph W).Adj (fun x => k ≤ h x) := by
    rintro ⟨γ, hnγ, ha, hz, hmem, hchain⟩
    change (γ.getLast hnγ).1 ∈ cd.support at hz
    change (γ.getLast hnγ).1 ∈ (stripColumnCrossing r hn).walk.reverse.support at hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hhigh ⟨γ, hnγ, ((stripColumnCrossing_support l hn _).mp ha).1,
      ((stripColumnCrossing_support r hn _).mp hz).1, hmem, hchain.imp (fun _ _ he => he.1)⟩
  obtain ⟨γ, hnγ, ha, hz, hmem, hchain⟩ :=
    generatedFaceQuad_low_ordinary_crossing_of_ambient ab bc cd da
      (fun he => hlr.ne (congrArg Prod.fst he))
      (fun he => hlr.ne' (congrArg Prod.fst he))
      (hrect.symm ▸ rectangleBoundaryWalk_isCycle l r hn hlr)
      (hrect.symm ▸ rectangleBoundaryWalk_edges l r hn hlr)
      h k (fun x y he => hstep x y he.1) hhigh'
  change (γ.getLast hnγ).1 ∈ da.support at hz
  have hza : (γ.getLast hnγ).1 ∈ (stripRowPath (a := (l, (0 : ℤ))) (b := (r, (0 : ℤ))) hlr.le rfl).support := by
    simpa only [da, Walk.support_reverse, List.mem_reverse] using hz
  exact ⟨γ, hnγ, ((mem_stripRowPath_support (a := (l, (n : ℤ))) (b := (r, (n : ℤ)))
    hlr.le rfl _).mp ha).2,
    ((mem_stripRowPath_support (a := (l, (0 : ℤ))) (b := (r, (0 : ℤ)))
      hlr.le rfl _).mp hza).2, hmem, hchain.imp (fun _ _ he => he.1)⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
