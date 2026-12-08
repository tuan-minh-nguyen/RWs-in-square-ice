import SquareIce.TorusLimit.AgreementPlanarGeometry

/-! # Filled bounded subsets of the plane -/

open Set Metric

namespace SquareIce.TorusLimit

private theorem isPreconnected_compl_planarClosedBall (c : ℝ × ℝ) (r : ℝ) :
    IsPreconnected (closedBall c r)ᶜ := by
  let right : Set (ℝ × ℝ) := {p | c.1 + r < p.1}
  let top : Set (ℝ × ℝ) := {p | c.2 + r < p.2}
  let left : Set (ℝ × ℝ) := {p | p.1 < c.1 - r}
  let bottom : Set (ℝ × ℝ) := {p | p.2 < c.2 - r}
  have hfst : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hsnd : IsLinearMap ℝ (Prod.snd : ℝ × ℝ → ℝ) :=
    (LinearMap.snd ℝ ℝ ℝ).isLinear
  have hr : IsPreconnected right := (convex_halfSpace_gt hfst _).isPreconnected
  have ht : IsPreconnected top := (convex_halfSpace_gt hsnd _).isPreconnected
  have hl : IsPreconnected left := (convex_halfSpace_lt hfst _).isPreconnected
  have hb : IsPreconnected bottom := (convex_halfSpace_lt hsnd _).isPreconnected
  have hrt : (right ∩ top).Nonempty := by
    refine ⟨(c.1 + r + 1, c.2 + r + 1), ?_, ?_⟩ <;>
      simp only [right, top, mem_ofPred_eq] <;> linarith
  have hrtl : ((right ∪ top) ∩ left).Nonempty := by
    refine ⟨(c.1 - r - 1, c.2 + r + 1), Or.inr ?_, ?_⟩ <;>
      simp only [top, left, mem_ofPred_eq] <;> linarith
  have hrtlb : (((right ∪ top) ∪ left) ∩ bottom).Nonempty := by
    refine ⟨(c.1 - r - 1, c.2 - r - 1), Or.inr ?_, ?_⟩ <;>
      simp only [left, bottom, mem_ofPred_eq] <;> linarith
  have heq : (closedBall c r)ᶜ = ((right ∪ top) ∪ left) ∪ bottom := by
    ext p
    simp only [mem_compl_iff, mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff,
      abs_le, mem_union, right, top, left, bottom, mem_ofPred_eq]
    simp only [not_and_or, not_le]
    constructor
    · rintro ((hl' | hr') | (hb' | ht'))
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inl (Or.inl (Or.inl (by linarith)))
      · exact Or.inr (by linarith)
      · exact Or.inl (Or.inl (Or.inr (by linarith)))
    · rintro (((hr' | ht') | hl') | hb')
      · exact Or.inl (Or.inr (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (Or.inl (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  rw [heq]
  exact IsPreconnected.union' hrtlb
    (IsPreconnected.union' hrtl (IsPreconnected.union' hrt hr ht) hl) hb

private theorem not_isBounded_compl_planarClosedBall (c : ℝ × ℝ) (r : ℝ) :
    ¬ Bornology.IsBounded (closedBall c r)ᶜ := by
  intro h
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall c).mp h
  let a := max 0 (max R r) + 1
  have ha : 0 ≤ a := by dsimp [a]; linarith [le_max_left (0 : ℝ) (max R r)]
  have hra : r < a := by dsimp [a]; linarith [le_max_right R r, le_max_right (0 : ℝ) (max R r)]
  have hRa : R < a := by dsimp [a]; linarith [le_max_left R r, le_max_right (0 : ℝ) (max R r)]
  let p := (c.1 + a, c.2)
  have hdist : dist p c = a := by
    simp [p, Prod.dist_eq, abs_of_nonneg ha, max_eq_left ha]
  have hp : p ∈ (closedBall c r)ᶜ := by
    simpa only [mem_compl_iff, mem_closedBall, hdist, not_le] using hra
  exact (not_le_of_gt hRa) (by simpa only [mem_closedBall, hdist] using hR hp)

private theorem not_isBounded_connectedComponentIn_of_outside
    {K : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} {p : ℝ × ℝ}
    (hK : K ⊆ closedBall c r) (hp : p ∈ (closedBall c r)ᶜ) :
    ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p) := by
  intro h
  exact not_isBounded_compl_planarClosedBall c r
    (h.subset ((isPreconnected_compl_planarClosedBall c r).subset_connectedComponentIn
      hp (compl_subset_compl.mpr hK)))

/-- A bounded complementary component of a set in a closed box lies entirely
inside that box. -/
theorem connectedComponentIn_subset_closedBall_of_isBounded
    {K : Set (ℝ × ℝ)} {c p : ℝ × ℝ} {r : ℝ}
    (hK : K ⊆ closedBall c r)
    (hp : Bornology.IsBounded (connectedComponentIn Kᶜ p)) :
    connectedComponentIn Kᶜ p ⊆ closedBall c r := by
  intro q hq
  by_contra hout
  exact not_isBounded_connectedComponentIn_of_outside hK hout
    (by rwa [← connectedComponentIn_eq hq])

/-- The closure of the region together with all bounded components of the
complement of the closure. -/
def filledPlanarRegion (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)}

theorem subset_filledPlanarRegion (C : Set (ℝ × ℝ)) : C ⊆ filledPlanarRegion C := by
  intro p hp
  change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ p)
  rw [connectedComponentIn_eq_empty (by simpa only [mem_compl_iff, not_not] using subset_closure hp)]
  exact Bornology.isBounded_empty

theorem filledPlanarRegion_subset_closedBall {C : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ}
    (hC : C ⊆ closedBall c r) : filledPlanarRegion C ⊆ closedBall c r := by
  intro p hp
  by_contra h
  exact not_isBounded_connectedComponentIn_of_outside
    (closure_minimal hC isClosed_closedBall) h hp

/-- Filling the bounded complementary components preserves the diameter. -/
theorem diam_filledPlanarRegion (C : Set (ℝ × ℝ)) (hC : Bornology.IsBounded C) :
    diam (filledPlanarRegion C) = diam C := by
  let d := diam C
  have hd : 0 ≤ d := diam_nonneg
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hC
  apply le_antisymm
  · apply diam_le_of_forall_dist_le hd
    intro p hp q hq
    have hball : C ⊆ closedBall q d := by
      intro x hx
      rw [mem_closedBall, dist_comm]
      exact filledPlanarRegion_subset_closedBall
        (fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hC hy hx)) hq
    exact filledPlanarRegion_subset_closedBall hball hp
  · exact diam_mono (subset_filledPlanarRegion C)
      (isBounded_closedBall.subset (filledPlanarRegion_subset_closedBall hR))

/-- For a bounded planar region, the fill is the complement of its unbounded
exterior component. Any point outside an enclosing box locates that component. -/
theorem filledPlanarRegion_eq_compl_exterior {C : Set (ℝ × ℝ)} {c p : ℝ × ℝ} {r : ℝ}
    (hC : C ⊆ closedBall c r) (hp : p ∈ (closedBall c r)ᶜ) :
    filledPlanarRegion C = (connectedComponentIn (closure C)ᶜ p)ᶜ := by
  have hK := closure_minimal hC isClosed_closedBall
  have hsub : (closedBall c r)ᶜ ⊆ (closure C)ᶜ := compl_subset_compl.mpr hK
  have houter := (isPreconnected_compl_planarClosedBall c r).subset_connectedComponentIn hp hsub
  ext q
  constructor
  · intro hq hqp
    have hu := not_isBounded_connectedComponentIn_of_outside hK hp
    have heq := connectedComponentIn_eq hqp
    change Bornology.IsBounded (connectedComponentIn (closure C)ᶜ q) at hq
    exact hu (by rwa [heq])
  · intro hnot
    by_contra hq
    change ¬ Bornology.IsBounded (connectedComponentIn (closure C)ᶜ q) at hq
    have hqK : q ∈ (closure C)ᶜ := by
      by_contra h
      apply hq
      rw [connectedComponentIn_eq_empty h]
      exact Bornology.isBounded_empty
    have hnotSub : ¬ connectedComponentIn (closure C)ᶜ q ⊆ closedBall c r :=
      fun hs => hq (isBounded_closedBall.subset hs)
    obtain ⟨z, hz, hout⟩ := Set.not_subset.mp hnotSub
    have heq := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq (houter hout)).symm
    have hmem := mem_connectedComponentIn hqK
    rw [heq] at hmem
    exact hnot hmem

end SquareIce.TorusLimit
