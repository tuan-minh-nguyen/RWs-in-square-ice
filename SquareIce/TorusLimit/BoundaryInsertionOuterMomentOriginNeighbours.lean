import SquareIce.TorusLimit.BoundaryInsertionOuterMomentGeneralZeroAdjacent

/-!
# Original old-law outer moments for two neighbours of the origin

If `u` and `v` both neighbour the normalized origin, every actual torus height
has absolute value one at both vertices.  After positive double wiring both
values are therefore exactly one and the new squared height difference is
identically zero.  The old average is exactly four times the probability that
the two signs disagree.  This proves the original, differently normalized
old-law comparison for arbitrary initial positive wiring and characterizes
both equality and strictness.

The argument does not average the fixed-fibre inequality over absolute
profiles and does not replace the original old law by an insertion-tilted law.
The public proof-pattern comparison is the complete finite-expectation body in
pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; its mechanism
is independently re-elaborated here.  No general nonadjacent comparison is
asserted beyond this exact geometric class.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

namespace OriginNeighbours

noncomputable section

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
set_option linter.style.haveILetI false

/-- Every neighbour of the normalized origin has absolute height one. -/
lemma abs_torusHeightAt_eq_one_of_adj_origin {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u : Vertex n}
    (hu : (torusGraph n).Adj u (0 : Vertex n)) :
    |torusHeightAt h u| = 1 := by
  have habs := GeneralZeroAdjacent.abs_torusHeightAt_adj h hu
  rwa [GeneralZeroAdjacent.torusHeightAt_normalizedOrigin, sub_zero] at habs

/-- The signed height at an origin neighbour is either `1` or `-1`. -/
lemma torusHeightAt_eq_one_or_neg_one_of_adj_origin {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u : Vertex n}
    (hu : (torusGraph n).Adj u (0 : Vertex n)) :
    torusHeightAt h u = 1 ∨ torusHeightAt h u = -1 := by
  have habs := abs_torusHeightAt_eq_one_of_adj_origin h hu
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with hval | hval
  · exact Or.inl hval
  · exact Or.inr hval

/-- Positivity selects the representative `1` at an origin neighbour. -/
lemma torusHeightAt_eq_one_of_pos_of_adj_origin {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u : Vertex n}
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hpos : 0 < torusHeightAt h u) : torusHeightAt h u = 1 := by
  have habs := abs_torusHeightAt_eq_one_of_adj_origin h hu
  rwa [abs_of_pos hpos] at habs

/-- On a positively doubly wired sector, two origin neighbours have zero
squared height difference. -/
lemma boundaryHeightDifferenceSq_eq_zero_of_pos_of_adj_origin {n : ℕ} [NeZero n]
    (h : TorusHeight n) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n))
    (hupos : 0 < torusHeightAt h u) (hvpos : 0 < torusHeightAt h v) :
    boundaryHeightDifferenceSq u v h = 0 := by
  rw [boundaryHeightDifferenceSq,
    torusHeightAt_eq_one_of_pos_of_adj_origin h hu hupos,
    torusHeightAt_eq_one_of_pos_of_adj_origin h hv hvpos]
  norm_num

/-- The observable of unequal origin-neighbour signs is exactly four. -/
lemma boundaryHeightDifferenceSq_eq_four_of_adj_origin_of_ne {n : ℕ} [NeZero n]
    (h : TorusHeight n) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n))
    (hne : torusHeightAt h u ≠ torusHeightAt h v) :
    boundaryHeightDifferenceSq u v h = 4 := by
  have huval := torusHeightAt_eq_one_or_neg_one_of_adj_origin h hu
  have hvval := torusHeightAt_eq_one_or_neg_one_of_adj_origin h hv
  have hdiff : torusHeightAt h u - torusHeightAt h v = 2 ∨
      torusHeightAt h u - torusHeightAt h v = -2 := by
    omega
  have hdiffR : (torusHeightAt h u : ℝ) - (torusHeightAt h v : ℝ) = 2 ∨
      (torusHeightAt h u : ℝ) - (torusHeightAt h v : ℝ) = -2 := by
    rcases hdiff with hdiff | hdiff
    · left
      exact_mod_cast hdiff
    · right
      exact_mod_cast hdiff
  rw [boundaryHeightDifferenceSq]
  rcases hdiffR with hdiffR | hdiffR <;> rw [hdiffR] <;> norm_num

/-- The sign-disagreement indicator for two vertices of an actual height. -/
def originNeighbourDisagreement {n : ℕ} [NeZero n]
    (u v : Vertex n) (h : TorusHeight n) : ℝ :=
  if torusHeightAt h u = torusHeightAt h v then 0 else 1

/-- For origin neighbours, the squared height difference is four times the
literal sign-disagreement indicator. -/
lemma boundaryHeightDifferenceSq_eq_four_mul_originNeighbourDisagreement
    {n : ℕ} [NeZero n] (h : TorusHeight n) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n)) :
    boundaryHeightDifferenceSq u v h =
      4 * originNeighbourDisagreement u v h := by
  by_cases heq : torusHeightAt h u = torusHeightAt h v
  · simp [boundaryHeightDifferenceSq, originNeighbourDisagreement, heq]
  · rw [originNeighbourDisagreement, if_neg heq,
      boundaryHeightDifferenceSq_eq_four_of_adj_origin_of_ne h u v hu hv heq]
    norm_num

/-- Positive double wiring makes the new average zero, including the empty
sector's literal zero-division convention. -/
theorem positiveBoundaryHeightAverage_doubleWiring_eq_zero_of_adj_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n)) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) = 0 := by
  unfold positiveBoundaryHeightAverage
  apply Finset.expect_eq_zero
  intro h _hh
  have hupos : 0 < torusHeightAt h.1 u := h.2 u
    (Set.mem_insert_of_mem v (Set.mem_insert u B))
  have hvpos : 0 < torusHeightAt h.1 v := h.2 v (Set.mem_insert v _)
  exact boundaryHeightDifferenceSq_eq_zero_of_pos_of_adj_origin
    h.1 u v hu hv hupos hvpos

/-- The original old average is exactly four times its finite sign-
disagreement probability. -/
theorem positiveBoundaryHeightAverage_eq_four_mul_disagreement_of_adj_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n)) :
    positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) =
      4 * positiveBoundaryHeightAverage B
        (fun h => originNeighbourDisagreement u v h.1) := by
  rw [positiveBoundaryHeightAverage, positiveBoundaryHeightAverage,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  calc
    (∑ h : PositiveBoundaryHeight n B, boundaryHeightDifferenceSq u v h.1) /
        Fintype.card (PositiveBoundaryHeight n B) =
      (∑ h : PositiveBoundaryHeight n B,
        4 * originNeighbourDisagreement u v h.1) /
          Fintype.card (PositiveBoundaryHeight n B) := by
        apply congrArg (fun z : ℝ => z / Fintype.card (PositiveBoundaryHeight n B))
        apply Finset.sum_congr rfl
        intro h _hh
        exact boundaryHeightDifferenceSq_eq_four_mul_originNeighbourDisagreement
          h.1 u v hu hv
    _ = 4 * (∑ h : PositiveBoundaryHeight n B,
        originNeighbourDisagreement u v h.1) /
          Fintype.card (PositiveBoundaryHeight n B) := by rw [Finset.mul_sum]
    _ = 4 * ((∑ h : PositiveBoundaryHeight n B,
        originNeighbourDisagreement u v h.1) /
          Fintype.card (PositiveBoundaryHeight n B)) := by ring

/-- **Original old-law order for two origin neighbours.** The new and old
sectors retain their literal distinct normalizations. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_of_adj_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n)) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) ≤
      positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) := by
  rw [positiveBoundaryHeightAverage_doubleWiring_eq_zero_of_adj_origin B u v hu hv]
  exact GeneralZeroAdjacent.positiveBoundaryHeightAverage_differenceSq_nonneg B u v

/-- Equality holds exactly when all old positively wired heights assign the
same sign to the two origin neighbours. -/
theorem positiveBoundaryHeightAverage_doubleWiring_eq_old_iff_of_adj_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n)) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) =
      positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) ↔
    ∀ h : PositiveBoundaryHeight n B,
      torusHeightAt h.1 u = torusHeightAt h.1 v := by
  rw [positiveBoundaryHeightAverage_doubleWiring_eq_zero_of_adj_origin B u v hu hv,
    positiveBoundaryHeightAverage_eq_four_mul_disagreement_of_adj_origin B u v hu hv]
  constructor
  · intro heq
    have hmean : positiveBoundaryHeightAverage B
        (fun h => originNeighbourDisagreement u v h.1) = 0 := by
      nlinarith
    unfold positiveBoundaryHeightAverage at hmean
    have hzero := (Fintype.expect_eq_zero_iff_of_nonneg
      (f := fun h : PositiveBoundaryHeight n B => originNeighbourDisagreement u v h.1)
      (fun h => by
        change 0 ≤ originNeighbourDisagreement u v h.1
        unfold originNeighbourDisagreement
        split_ifs <;> norm_num)).mp hmean
    intro h
    have hh := congrFun hzero h
    by_contra hne
    simp [originNeighbourDisagreement, hne] at hh
  · intro hall
    have hmean : positiveBoundaryHeightAverage B
        (fun h => originNeighbourDisagreement u v h.1) = 0 := by
      unfold positiveBoundaryHeightAverage
      apply Finset.expect_eq_zero
      intro h _hh
      simp [originNeighbourDisagreement, hall h]
    rw [hmean]
    norm_num

/-- **Strict original old-law order whenever an old height assigns opposite
signs to the two origin neighbours.** -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_old_of_adj_origin_of_exists_ne
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n))
    (hex : ∃ h : PositiveBoundaryHeight n B,
      torusHeightAt h.1 u ≠ torusHeightAt h.1 v) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) <
      positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) := by
  rw [positiveBoundaryHeightAverage_doubleWiring_eq_zero_of_adj_origin B u v hu hv,
    positiveBoundaryHeightAverage_eq_four_mul_disagreement_of_adj_origin B u v hu hv]
  have hpos : 0 < positiveBoundaryHeightAverage B
      (fun h => originNeighbourDisagreement u v h.1) := by
    unfold positiveBoundaryHeightAverage
    apply Finset.expect_pos'
    · intro h _hh
      unfold originNeighbourDisagreement
      split_ifs <;> norm_num
    · obtain ⟨h, hne⟩ := hex
      exact ⟨h, Finset.mem_univ _, by simp [originNeighbourDisagreement, hne]⟩
  nlinarith

/-- A free, distinct pair of old sign components at the two origin neighbours
also proves strictness.  This is an actual fixed-profile geometric criterion,
not an assumption about the old outer covariance. -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_old_of_adj_origin_of_free_free
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (hu : (torusGraph n).Adj u (0 : Vertex n))
    (hv : (torusGraph n).Adj v (0 : Vertex n))
    (ξ : PositiveBoundaryProfile n B)
    (u' v' : positiveSupport ξ.1) (hu_eq : u'.1 = u) (hv_eq : v'.1 = v)
    (hufree : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk u'))
    (hvfree : ¬ ComponentTouches ξ.1 B
      ((positiveSupportGraph ξ.1).connectedComponentMk v'))
    (huv : (positiveSupportGraph ξ.1).connectedComponentMk u' ≠
      (positiveSupportGraph ξ.1).connectedComponentMk v') :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) <
      positiveBoundaryHeightAverage B (fun h => boundaryHeightDifferenceSq u v h.1) := by
  have huadj : (torusGraph n).Adj u'.1 (0 : Vertex n) := by rw [hu_eq]; exact hu
  have hvadj : (torusGraph n).Adj v'.1 (0 : Vertex n) := by rw [hv_eq]; exact hv
  have huone : torusHeightAt ξ.1.1 u'.1 = 1 :=
    torusHeightAt_eq_one_of_pos_of_adj_origin ξ.1.1 huadj u'.2
  have hvone : torusHeightAt ξ.1.1 v'.1 = 1 :=
    torusHeightAt_eq_one_of_pos_of_adj_origin ξ.1.1 hvadj v'.2
  have havg := boundaryFiberAverage_heightDifference_sq_free_free
    ξ.1 B ξ.2 u' v' hufree hvfree huv
  rw [huone, hvone] at havg
  norm_num at havg
  have havgF : boundaryFiberAverage ξ.1 B
      (fun h => boundaryHeightDifferenceSq u v h.1.1) = 2 := by
    rw [hu_eq, hv_eq] at havg
    simpa only [boundaryHeightDifferenceSq, boundarySignedHeight] using havg
  unfold boundaryFiberAverage at havgF
  have hne : (𝔼 h : BoundaryHeightFiber ξ.1 B,
      boundaryHeightDifferenceSq u v h.1.1) ≠ 0 := by
    rw [havgF]
    norm_num
  obtain ⟨h, _hh, hne⟩ := Finset.exists_ne_zero_of_expect_ne_zero hne
  apply positiveBoundaryHeightAverage_doubleWiring_lt_old_of_adj_origin_of_exists_ne
    B u v hu hv
  refine ⟨⟨h.1.1, h.2⟩, ?_⟩
  intro heq
  apply hne
  simp [boundaryHeightDifferenceSq, heq]

/-- The usual horizontal and vertical neighbours of the origin on the
four-torus are a nonadjacent, non-origin pair in the class above. -/
lemma fourTorus_originNeighbourPair :
    ((1, 0) : Vertex 4) ≠ (0 : Vertex 4) ∧
    ((0, 1) : Vertex 4) ≠ (0 : Vertex 4) ∧
    (1, 0) ≠ ((0, 1) : Vertex 4) ∧
    ¬ (torusGraph 4).Adj (1, 0) (0, 1) ∧
    (torusGraph 4).Adj (1, 0) (0 : Vertex 4) ∧
    (torusGraph 4).Adj (0, 1) (0 : Vertex 4) := by
  have hu : (torusGraph 4).Adj (1, 0) (0 : Vertex 4) := by
    refine ⟨by decide, (1, 0), (0, 0), Or.inr (Or.inl rfl), by decide, by decide⟩
  have hv : (torusGraph 4).Adj (0, 1) (0 : Vertex 4) := by
    refine ⟨by decide, (0, 1), (0, 0), Or.inr (Or.inr (Or.inr rfl)),
      by decide, by decide⟩
  refine ⟨by decide, by decide, by decide, ?_, hu, hv⟩
  rintro ⟨-, x, y, hxy, hx, hy⟩
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    rw [vertexMod_add, hx] at hy
    norm_num [vertexMod] at hy
    revert hy
    decide
  · subst x
    rw [vertexMod_add, hy] at hx
    norm_num [vertexMod] at hx
    revert hx
    decide
  · subst y
    rw [vertexMod_add, hx] at hy
    norm_num [vertexMod] at hy
    revert hy
    decide
  · subst x
    rw [vertexMod_add, hy] at hx
    norm_num [vertexMod] at hx
    revert hx
    decide

end
end OriginNeighbours
end SquareIce.TorusLimit
