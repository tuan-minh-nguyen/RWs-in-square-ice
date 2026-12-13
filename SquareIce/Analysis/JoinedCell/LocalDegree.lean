import SquareIce.Analysis.JoinedCell.CutoffSobolev

/-!
# Local incidence and mass control on the joined finite cell

On each rectangular grid we count horizontal and vertical edges at each
vertex, distinguishing the two endpoints. We retain edge multiplicities.
After identification along the boundary, we bound the conductance degree
by eight times the vertex mass, uniformly in the side lengths. Boundary
vertices have twice the mass of interior vertices.

We apply the degree bound to the Caccioppoli inequality with a cutoff.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private lemma copyVertex_injective (U : Rect) (s : Bool) :
    Function.Injective (copyVertex U s) := by
  intro x y hxy
  cases s
  · simpa [copyVertex] using hxy
  · by_cases hx : onBoundary U x <;> by_cases hy : onBoundary U y <;>
      simp [copyVertex, hx, hy] at hxy ⊢
    all_goals exact hxy

private lemma leftEndpoint_ne_rightEndpoint (U : Rect) (e : Edge U) :
    leftEndpoint U e ≠ rightEndpoint U e := by
  cases e with
  | inl e =>
      intro h
      have hv := congrArg (fun x : Vertex U => x.1.val) h
      simp [leftEndpoint, rightEndpoint] at hv
  | inr e =>
      intro h
      have hv := congrArg (fun x : Vertex U => x.2.val) h
      simp [leftEndpoint, rightEndpoint] at hv

private lemma sum_bondIndicator_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b x : ι) (hab : a ≠ b) :
    (∑ y, bondIndicator a b x y) =
      (if x = a then (1 : ℝ) else 0) + (if x = b then (1 : ℝ) else 0) := by
  classical
  by_cases hxa : x = a
  · subst x
    simp [bondIndicator, hab]
  · by_cases hxb : x = b
    · subst x
      simp [bondIndicator, hxa]
    · simp [bondIndicator, hxa, hxb]

private lemma leftEndpoint_inl_injective (U : Rect) :
    Function.Injective (fun e : HEdge U => leftEndpoint U (Sum.inl e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [leftEndpoint, Prod.mk.injEq] at h
  have hi := congrArg Fin.val h.1
  exact Prod.ext (Fin.ext hi) h.2

private lemma rightEndpoint_inl_injective (U : Rect) :
    Function.Injective (fun e : HEdge U => rightEndpoint U (Sum.inl e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [rightEndpoint, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (Nat.succ.inj (congrArg Fin.val h.1))) h.2

private lemma leftEndpoint_inr_injective (U : Rect) :
    Function.Injective (fun e : VEdge U => leftEndpoint U (Sum.inr e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [leftEndpoint, Prod.mk.injEq] at h
  have hj := congrArg Fin.val h.2
  exact Prod.ext h.1 (Fin.ext hj)

private lemma rightEndpoint_inr_injective (U : Rect) :
    Function.Injective (fun e : VEdge U => rightEndpoint U (Sum.inr e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [rightEndpoint, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Fin.ext (Nat.succ.inj (congrArg Fin.val h.2)))

/-- In each of the four possible orientations, at most one edge has
the prescribed endpoint. Its weight depends only on that endpoint. -/
private lemma endpoint_weight_le {α β : Type*} [Fintype α] [DecidableEq β]
    {e : α → β} (he : Function.Injective e) (w : β → ℝ) (v : β) (hw : 0 ≤ w v) :
    (∑ a, w (e a) * (if v = e a then (1 : ℝ) else 0)) ≤ w v := by
  classical
  by_cases h : ∃ a, v = e a
  · obtain ⟨a, rfl⟩ := h
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [show e a ≠ e b from fun h => hba (he h.symm)]
    · simp
  · simp only [not_exists] at h
    simpa [h] using hw

private lemma inl_eq_copyVertex_true (U : Rect) (v z : Vertex U) :
    (Sum.inl v = copyVertex U true z) ↔ v = z ∧ onBoundary U v := by
  by_cases hvz : v = z
  · subst z
    by_cases hv : onBoundary U v <;> simp [copyVertex, hv]
  · by_cases hz : onBoundary U z <;> simp [copyVertex, hvz, hz]

private lemma inr_eq_copyVertex_true (U : Rect) (v : Interior U) (z : Vertex U) :
    (Sum.inr v = copyVertex U true z) ↔ v.1 = z := by
  by_cases hvz : v.1 = z
  · subst z
    simp [copyVertex, v.2]
  · by_cases hz : onBoundary U z <;>
      simp [copyVertex, hvz, hz, Subtype.ext_iff, eq_comm]

def copyIncidentDegree (U : Rect) (v : Vertex U) : ℝ :=
  ∑ e : Edge U, edgeWeight U e *
    ((if v = leftEndpoint U e then (1 : ℝ) else 0) +
      (if v = rightEndpoint U e then (1 : ℝ) else 0))

private lemma horizontal_left_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
      (if v = leftEndpoint U (Sum.inl e) then (1 : ℝ) else 0)) ≤ coordWeight U.n v.2 := by
  exact endpoint_weight_le (leftEndpoint_inl_injective U)
    (fun x => coordWeight U.n x.2) v (coordWeight_pos _).le

private lemma horizontal_right_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
      (if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0)) ≤ coordWeight U.n v.2 := by
  exact endpoint_weight_le (rightEndpoint_inl_injective U)
    (fun x => coordWeight U.n x.2) v (coordWeight_pos _).le

private lemma vertical_left_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
      (if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤ coordWeight U.m v.1 := by
  exact endpoint_weight_le (leftEndpoint_inr_injective U)
    (fun x => coordWeight U.m x.1) v (coordWeight_pos _).le

private lemma vertical_right_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
      (if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤ coordWeight U.m v.1 := by
  exact endpoint_weight_le (rightEndpoint_inr_injective U)
    (fun x => coordWeight U.m x.1) v (coordWeight_pos _).le

private lemma copyIncidentDegree_le_two_coordWeight_add (U : Rect) (v : Vertex U) :
    copyIncidentDegree U v ≤
      2 * (coordWeight U.m v.1 + coordWeight U.n v.2) := by
  classical
  unfold copyIncidentDegree
  rw [Fintype.sum_sum_type]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hhl := horizontal_left_weighted_le U v
  have hhr := horizontal_right_weighted_le U v
  have hvl := vertical_left_weighted_le U v
  have hvr := vertical_right_weighted_le U v
  linarith

private lemma half_le_coordWeight {N : ℕ} (i : Fin (N + 1)) :
    1 / 2 ≤ coordWeight N i := by
  unfold coordWeight
  split <;> norm_num

theorem copyIncidentDegree_le_eight_vertexWeight (U : Rect) (v : Vertex U) :
    copyIncidentDegree U v ≤ 8 * vertexWeight U v := by
  have hmain := copyIncidentDegree_le_two_coordWeight_add U v
  have hx := half_le_coordWeight v.1
  have hy := half_le_coordWeight v.2
  have hx0 := (coordWeight_pos v.1).le
  have hy0 := (coordWeight_pos v.2).le
  have hp1 : 0 ≤ coordWeight U.m v.1 * (2 * coordWeight U.n v.2 - 1) :=
    mul_nonneg hx0 (by linarith)
  have hp2 : 0 ≤ coordWeight U.n v.2 * (2 * coordWeight U.m v.1 - 1) :=
    mul_nonneg hy0 (by linarith)
  unfold vertexWeight
  nlinarith

lemma joinedDegree_endpointIncidence (U : Rect) (x : JoinedVertex U) :
    conductanceDegree (joinedConductance U) x =
      ∑ z : Bool × Edge U, edgeWeight U z.2 *
        ((if x = copyVertex U z.1 (leftEndpoint U z.2) then (1 : ℝ) else 0) +
          (if x = copyVertex U z.1 (rightEndpoint U z.2) then (1 : ℝ) else 0)) := by
  classical
  unfold conductanceDegree joinedConductance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum]
  rw [sum_bondIndicator_at _ _ _ (fun h =>
    leftEndpoint_ne_rightEndpoint U z.2 (copyVertex_injective U z.1 h))]

theorem conductanceDegree_joined_inl (U : Rect) (v : Vertex U) :
    conductanceDegree (joinedConductance U) (Sum.inl v) =
      (if onBoundary U v then 2 else 1) * copyIncidentDegree U v := by
  classical
  rw [joinedDegree_endpointIncidence, Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hv : onBoundary U v
  · simp_rw [inl_eq_copyVertex_true]
    simp [copyVertex, hv, copyIncidentDegree]
    ring
  · simp_rw [inl_eq_copyVertex_true]
    simp [copyVertex, hv, copyIncidentDegree]

theorem conductanceDegree_joined_inr (U : Rect) (v : Interior U) :
    conductanceDegree (joinedConductance U) (Sum.inr v) =
      copyIncidentDegree U v.1 := by
  classical
  rw [joinedDegree_endpointIncidence, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [inr_eq_copyVertex_true]
  simp [copyVertex, copyIncidentDegree]

theorem joinedDegree_le_eight_mul_weight (U : Rect) (x : JoinedVertex U) :
    conductanceDegree (joinedConductance U) x ≤ 8 * joinedWeight U x := by
  cases x with
  | inl v =>
      rw [conductanceDegree_joined_inl]
      have hd := copyIncidentDegree_le_eight_vertexWeight U v
      by_cases hv : onBoundary U v
      · simp only [hv, if_true, joinedWeight]
        nlinarith
      · simpa [hv, joinedWeight] using hd
  | inr v =>
      rw [conductanceDegree_joined_inr]
      exact copyIncidentDegree_le_eight_vertexWeight U v.1


/-- The explicit local degree/mass estimate sharpens the joined cutoff
Caccioppoli bound while preserving its local cutoff-jump and signed-source
hypotheses. -/
theorem joinedDirichletEnergy_cutoff_le_eight
    (U : Rect) (f η S : JoinedVertex U → ℝ) (δ : ℝ)
    (hη : ∀ x y, 0 < joinedConductance U x y →
      (η y - η x) ^ 2 ≤ δ ^ 2)
    (hsource : ∀ x,
      -joinedWeight U x * generatorIncrement (joinedGenerator U) f x = S x) :
    orderedDirichletEnergy (joinedConductance U) (fun x => η x * f x) ≤
      2 * (∑ x, S x * η x ^ 2 * f x) +
        δ ^ 2 * 8 * orderedVertexMoment (joinedWeight U) f := by
  exact joinedDirichletEnergy_cutoff_le_degree_moment U f η S 8 δ
    (joinedDegree_le_eight_mul_weight U) hη hsource

end

end SquareIce.CellGrid.Rect
