import SquareIce.Analysis.CellJoinedCutoffSobolev

/-!
# Local incidence and mass control on the joined finite cell

Wave73 supplied a finite degree/mass constant using cardinalities of the whole
vertex and bond spaces.  This module instead evaluates the literal endpoint
incidence.  On one rectangular copy, a vertex has at most one horizontal edge
for each endpoint orientation and at most one vertical edge for each endpoint
orientation.  Exact edge multiplicities are retained.

The two endpoint formulas for the boundary-identified graph then show that its
actual conductance degree is at most eight times its literal joined mass.  The
factor eight is uniform in the rectangle; it is an upper bound, not a claim
that every vertex has degree eight.  Boundary mass doubling and interior
second-copy vertices are handled separately.  The main estimate improves the
cutoff-localized Caccioppoli bound without assigning positive conductance to
zero-conductance pairs, and is not a Sobolev inequality or Moser iteration.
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
  have hi : i = i' := by
    apply Fin.ext
    exact congrArg (fun k : Fin (U.m + 1) => k.val) h.1
  have hj : j = j' := h.2
  cases hi
  cases hj
  rfl

private lemma rightEndpoint_inl_injective (U : Rect) :
    Function.Injective (fun e : HEdge U => rightEndpoint U (Sum.inl e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [rightEndpoint, Prod.mk.injEq] at h
  have hi : i = i' := by
    apply Fin.ext
    have hv := congrArg Fin.val h.1
    dsimp at hv ⊢
    omega
  have hj : j = j' := h.2
  cases hi
  cases hj
  rfl

private lemma leftEndpoint_inr_injective (U : Rect) :
    Function.Injective (fun e : VEdge U => leftEndpoint U (Sum.inr e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [leftEndpoint, Prod.mk.injEq] at h
  have hj : j = j' := by
    apply Fin.ext
    exact congrArg (fun k : Fin (U.n + 1) => k.val) h.2
  have hi : i = i' := h.1
  cases hi
  cases hj
  rfl

private lemma rightEndpoint_inr_injective (U : Rect) :
    Function.Injective (fun e : VEdge U => rightEndpoint U (Sum.inr e)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [rightEndpoint, Prod.mk.injEq] at h
  have hi : i = i' := h.1
  have hj : j = j' := by
    apply Fin.ext
    have hv := congrArg Fin.val h.2
    dsimp at hv ⊢
    omega
  cases hi
  cases hj
  rfl

private lemma sum_ite_le_one_of_subsingleton {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p]
    (hp : ∀ a b, p a → p b → a = b) :
    (∑ a, if p a then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ a, p a
  · obtain ⟨a, ha⟩ := h
    calc
      (∑ b, if p b then (1 : ℝ) else 0) = if p a then (1 : ℝ) else 0 := by
        apply Finset.sum_eq_single a
        · intro b _ hba
          have hpb : ¬ p b := fun hb => hba (hp b a hb ha)
          simp [hpb]
        · simp
      _ ≤ 1 := by split <;> norm_num
  · simp only [not_exists] at h
    simp [h]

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
  classical
  have hsum : (∑ e : HEdge U,
      if v = leftEndpoint U (Sum.inl e) then (1 : ℝ) else 0) ≤ 1 := by
    apply sum_ite_le_one_of_subsingleton
    intro a b ha hb
    exact leftEndpoint_inl_injective U (ha.symm.trans hb)
  calc
    (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
        (if v = leftEndpoint U (Sum.inl e) then (1 : ℝ) else 0)) ≤
        ∑ e : HEdge U, coordWeight U.n v.2 *
          (if v = leftEndpoint U (Sum.inl e) then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : v = leftEndpoint U (Sum.inl e)
      · have he : e.2 = v.2 := (congrArg Prod.snd h).symm
        rw [if_pos h]
        simp only [mul_one]
        change coordWeight U.n e.2 ≤ coordWeight U.n v.2
        rw [he]
      · simp [h]
    _ = coordWeight U.n v.2 * ∑ e : HEdge U,
        (if v = leftEndpoint U (Sum.inl e) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ ≤ coordWeight U.n v.2 * 1 :=
      mul_le_mul_of_nonneg_left hsum (coordWeight_pos _).le
    _ = coordWeight U.n v.2 := by ring

private lemma horizontal_right_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
      (if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0)) ≤ coordWeight U.n v.2 := by
  classical
  have hsum : (∑ e : HEdge U,
      if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0) ≤ 1 := by
    apply sum_ite_le_one_of_subsingleton
    intro a b ha hb
    exact rightEndpoint_inl_injective U (ha.symm.trans hb)
  calc
    (∑ e : HEdge U, edgeWeight U (Sum.inl e) *
        (if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0)) ≤
        ∑ e : HEdge U, coordWeight U.n v.2 *
          (if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : v = rightEndpoint U (Sum.inl e)
      · have he : e.2 = v.2 := (congrArg Prod.snd h).symm
        rw [if_pos h]
        simp only [mul_one]
        change coordWeight U.n e.2 ≤ coordWeight U.n v.2
        rw [he]
      · simp [h]
    _ = coordWeight U.n v.2 * ∑ e : HEdge U,
        (if v = rightEndpoint U (Sum.inl e) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ ≤ coordWeight U.n v.2 * 1 :=
      mul_le_mul_of_nonneg_left hsum (coordWeight_pos _).le
    _ = coordWeight U.n v.2 := by ring

private lemma vertical_left_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
      (if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤ coordWeight U.m v.1 := by
  classical
  have hsum : (∑ e : VEdge U,
      if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0) ≤ 1 := by
    apply sum_ite_le_one_of_subsingleton
    intro a b ha hb
    exact leftEndpoint_inr_injective U (ha.symm.trans hb)
  calc
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
        (if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤
        ∑ e : VEdge U, coordWeight U.m v.1 *
          (if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : v = leftEndpoint U (Sum.inr e)
      · have he : e.1 = v.1 := (congrArg Prod.fst h).symm
        rw [if_pos h]
        simp only [mul_one]
        change coordWeight U.m e.1 ≤ coordWeight U.m v.1
        rw [he]
      · simp [h]
    _ = coordWeight U.m v.1 * ∑ e : VEdge U,
        (if v = leftEndpoint U (Sum.inr e) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ ≤ coordWeight U.m v.1 * 1 :=
      mul_le_mul_of_nonneg_left hsum (coordWeight_pos _).le
    _ = coordWeight U.m v.1 := by ring

private lemma vertical_right_weighted_le (U : Rect) (v : Vertex U) :
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
      (if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤ coordWeight U.m v.1 := by
  classical
  have hsum : (∑ e : VEdge U,
      if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0) ≤ 1 := by
    apply sum_ite_le_one_of_subsingleton
    intro a b ha hb
    exact rightEndpoint_inr_injective U (ha.symm.trans hb)
  calc
    (∑ e : VEdge U, edgeWeight U (Sum.inr e) *
        (if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0)) ≤
        ∑ e : VEdge U, coordWeight U.m v.1 *
          (if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases h : v = rightEndpoint U (Sum.inr e)
      · have he : e.1 = v.1 := (congrArg Prod.fst h).symm
        rw [if_pos h]
        simp only [mul_one]
        change coordWeight U.m e.1 ≤ coordWeight U.m v.1
        rw [he]
      · simp [h]
    _ = coordWeight U.m v.1 * ∑ e : VEdge U,
        (if v = rightEndpoint U (Sum.inr e) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
    _ ≤ coordWeight U.m v.1 * 1 :=
      mul_le_mul_of_nonneg_left hsum (coordWeight_pos _).le
    _ = coordWeight U.m v.1 := by ring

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

private lemma joinedDegree_expand (U : Rect) (x : JoinedVertex U) :
    conductanceDegree (joinedConductance U) x =
      ∑ s : Bool, ∑ e : Edge U, edgeWeight U e *
        ((if x = copyVertex U s (leftEndpoint U e) then (1 : ℝ) else 0) +
          (if x = copyVertex U s (rightEndpoint U e) then (1 : ℝ) else 0)) := by
  classical
  unfold conductanceDegree joinedConductance
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [← Finset.mul_sum]
  rw [sum_bondIndicator_at _ _ _ (fun h =>
    leftEndpoint_ne_rightEndpoint U e (copyVertex_injective U s h))]

theorem conductanceDegree_joined_inl (U : Rect) (v : Vertex U) :
    conductanceDegree (joinedConductance U) (Sum.inl v) =
      (if onBoundary U v then 2 else 1) * copyIncidentDegree U v := by
  classical
  rw [joinedDegree_expand, Fintype.sum_bool]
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
  rw [joinedDegree_expand, Fintype.sum_bool]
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

#print axioms copyIncidentDegree
#print axioms copyIncidentDegree_le_eight_vertexWeight
#print axioms conductanceDegree_joined_inl
#print axioms conductanceDegree_joined_inr
#print axioms joinedDegree_le_eight_mul_weight
#print axioms joinedDirichletEnergy_cutoff_le_eight

end

end SquareIce.CellGrid.Rect
