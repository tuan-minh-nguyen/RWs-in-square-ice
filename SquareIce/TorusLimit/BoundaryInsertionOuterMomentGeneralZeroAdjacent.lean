import SquareIce.TorusLimit.BoundaryInsertionOuterMoment

/-!
# Original old-law outer moments: zero and adjacent faces in every modulus

This module settles two exact classes of the original, differently normalized
old-law comparison without any finite-enumeration certificate. Adjacent torus
faces have squared height difference one on every actual periodic height.
Consequently both normalized averages equal one when their sectors are
nonempty; an empty new sector has average zero by Lean's literal `0 / 0` rule.
The normalized origin has height zero in every configuration, so wiring it
positively gives an empty new sector and the new average is again zero.

No comparison for a nonadjacent, non-origin pair is asserted. In particular,
the existing fixed-fibre inequality and its insertion-tilted outer comparison
are not silently transferred to the original old normalization. The proofs
below use only the actual `TorusHeight` Lipschitz condition and elementary
finite averages; no foreign model or unproved profile comparison is used.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

namespace GeneralZeroAdjacent

noncomputable section

set_option linter.style.haveILetI false

/-- A larger positive-boundary sector restricts to the old sector. -/
def positiveBoundaryHeightRestrict {n : ℕ} [NeZero n]
    {B B' : Set (Vertex n)} (hBB : B ⊆ B')
    (h : PositiveBoundaryHeight n B') : PositiveBoundaryHeight n B :=
  ⟨h.1, fun _u hu => h.2 _ (hBB hu)⟩

/-- Empty signed sectors have zero average by the literal division-by-zero
convention; no nonempty law is manufactured. -/
lemma positiveBoundaryHeightAverage_eq_zero_of_isEmpty {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) [IsEmpty (PositiveBoundaryHeight n B)]
    (F : PositiveBoundaryHeight n B → ℝ) :
    positiveBoundaryHeightAverage B F = 0 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card]
  simp

/-- Nonnegative observables have nonnegative average, including on an empty
sector. -/
lemma positiveBoundaryHeightAverage_nonneg {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (F : PositiveBoundaryHeight n B → ℝ)
    (hF : ∀ h, 0 ≤ F h) : 0 ≤ positiveBoundaryHeightAverage B F := by
  unfold positiveBoundaryHeightAverage
  exact Finset.expect_nonneg (fun h _ => hF h)

/-- The squared height difference is nonnegative on every actual sector. -/
lemma positiveBoundaryHeightAverage_differenceSq_nonneg {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u v : Vertex n) :
    0 ≤ positiveBoundaryHeightAverage B
      (fun h => boundaryHeightDifferenceSq u v h.1) := by
  apply positiveBoundaryHeightAverage_nonneg
  intro h
  exact sq_nonneg _

/-- Unit jumps of an actual periodic height across an edge of the torus graph. -/
lemma abs_torusHeightAt_adj {n : ℕ} [NeZero n]
    (h : TorusHeight n) {u v : Vertex n} (huv : (torusGraph n).Adj u v) :
    |torusHeightAt h u - torusHeightAt h v| = 1 := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := huv
  have h1 : torusHeightAt h u = h.1.1 x := by
    rw [← hx, torusHeightAt_vertexMod]
  have h2 : torusHeightAt h v = h.1.1 y := by
    rw [← hy, torusHeightAt_vertexMod]
  rw [h1, h2]
  exact h.1.2.2 x y hxy

/-- The original observable is identically one on adjacent faces, before any
normalization or conditioning. -/
lemma boundaryHeightDifferenceSq_eq_one_of_adj {n : ℕ} [NeZero n]
    (u v : Vertex n) (huv : (torusGraph n).Adj u v) (h : TorusHeight n) :
    boundaryHeightDifferenceSq u v h = 1 := by
  have habs := abs_torusHeightAt_adj h huv
  have hsq : (torusHeightAt h u - torusHeightAt h v) ^ 2 = 1 := by
    rw [← sq_abs, habs]
    norm_num
  unfold boundaryHeightDifferenceSq
  exact_mod_cast hsq

/-- On a nonempty sector, the old/new adjacency average is exactly one. This
uses the sector's own literal cardinality, not the other sector's denominator. -/
lemma positiveBoundaryHeightAverage_eq_one_of_adj {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u v : Vertex n)
    [Nonempty (PositiveBoundaryHeight n B)]
    (huv : (torusGraph n).Adj u v) :
    positiveBoundaryHeightAverage B
      (fun h => boundaryHeightDifferenceSq u v h.1) = 1 := by
  rw [positiveBoundaryHeightAverage]
  calc
    (𝔼 h : PositiveBoundaryHeight n B, boundaryHeightDifferenceSq u v h.1) =
        𝔼 _h : PositiveBoundaryHeight n B, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro h _h
      exact boundaryHeightDifferenceSq_eq_one_of_adj u v huv h.1
    _ = 1 := Fintype.expect_const _

/-- **General-modulus original old-law order for adjacent faces.** No
nonemptiness premise is needed: if the new sector is empty its average is zero,
while the old square average is nonnegative. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_of_adj
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    (huv : (torusGraph n).Adj u v) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) ≤
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq u v h.1) := by
  cases isEmpty_or_nonempty
      (PositiveBoundaryHeight n (doubleWiredBoundary B u v)) with
  | inl hEmpty =>
      letI := hEmpty
      rw [positiveBoundaryHeightAverage_eq_zero_of_isEmpty]
      exact positiveBoundaryHeightAverage_differenceSq_nonneg B u v
  | inr hNonempty =>
      letI : Nonempty (PositiveBoundaryHeight n (doubleWiredBoundary B u v)) :=
        hNonempty
      letI : Nonempty (PositiveBoundaryHeight n B) :=
        ⟨positiveBoundaryHeightRestrict (subset_doubleWiredBoundary B u v)
          (Classical.arbitrary
            (PositiveBoundaryHeight n (doubleWiredBoundary B u v)))⟩
      rw [positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv,
        positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv]

/-- With a nonempty old sector, equality for adjacent faces holds exactly when
the new sector is nonempty. -/
theorem positiveBoundaryHeightAverage_doubleWiring_eq_old_iff_nonempty_of_adj
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    [Nonempty (PositiveBoundaryHeight n B)]
    (huv : (torusGraph n).Adj u v) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) =
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq u v h.1) ↔
    Nonempty (PositiveBoundaryHeight n (doubleWiredBoundary B u v)) := by
  constructor
  · intro heq
    cases isEmpty_or_nonempty
        (PositiveBoundaryHeight n (doubleWiredBoundary B u v)) with
    | inl hEmpty =>
        letI := hEmpty
        rw [positiveBoundaryHeightAverage_eq_zero_of_isEmpty,
          positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv] at heq
        norm_num at heq
    | inr hNonempty => exact hNonempty
  · intro hNonempty
    letI : Nonempty (PositiveBoundaryHeight n (doubleWiredBoundary B u v)) :=
      hNonempty
    rw [positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv,
      positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv]

/-- An empty adjacent new sector is strictly below the nonempty old sector. -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_old_of_adj_of_isEmpty
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u v : Vertex n)
    [Nonempty (PositiveBoundaryHeight n B)]
    [IsEmpty (PositiveBoundaryHeight n (doubleWiredBoundary B u v))]
    (huv : (torusGraph n).Adj u v) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) <
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq u v h.1) := by
  rw [positiveBoundaryHeightAverage_eq_zero_of_isEmpty,
    positiveBoundaryHeightAverage_eq_one_of_adj _ _ _ huv]
  norm_num

/-- The normalized origin has height zero in every actual torus height. -/
lemma torusHeightAt_normalizedOrigin {n : ℕ} [NeZero n]
    (h : TorusHeight n) : torusHeightAt h (0 : Vertex n) = 0 := by
  rw [show (0 : Vertex n) = vertexMod n (0 : Lattice) by
    apply Prod.ext <;> simp [vertexMod], torusHeightAt_vertexMod]
  exact h.1.2.1

/-- Positive wiring on the left at the normalized origin has no configurations. -/
lemma isEmpty_positiveBoundaryHeight_doubleWiring_left_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (v : Vertex n) :
    IsEmpty (PositiveBoundaryHeight n
      (doubleWiredBoundary B (0 : Vertex n) v)) := by
  refine ⟨fun h => ?_⟩
  have hp := h.2 (0 : Vertex n)
    (Set.mem_insert_of_mem v (Set.mem_insert (0 : Vertex n) B))
  rw [torusHeightAt_normalizedOrigin] at hp
  exact (lt_irrefl 0 hp)

/-- Positive wiring on the right at the normalized origin has no configurations. -/
lemma isEmpty_positiveBoundaryHeight_doubleWiring_right_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u : Vertex n) :
    IsEmpty (PositiveBoundaryHeight n
      (doubleWiredBoundary B u (0 : Vertex n))) := by
  refine ⟨fun h => ?_⟩
  have hp := h.2 (0 : Vertex n)
    (Set.mem_insert (0 : Vertex n) (Set.insert u B))
  rw [torusHeightAt_normalizedOrigin] at hp
  exact (lt_irrefl 0 hp)

/-- **Origin rows in every modulus.** The empty new average is zero and the
original old square average is nonnegative. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_of_left_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (v : Vertex n) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B (0 : Vertex n) v)
        (fun h => boundaryHeightDifferenceSq (0 : Vertex n) v h.1) ≤
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq (0 : Vertex n) v h.1) := by
  letI := isEmpty_positiveBoundaryHeight_doubleWiring_left_origin B v
  rw [positiveBoundaryHeightAverage_eq_zero_of_isEmpty]
  exact positiveBoundaryHeightAverage_differenceSq_nonneg B 0 v

/-- The corresponding origin columns in every modulus. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_of_right_origin
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u : Vertex n) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u (0 : Vertex n))
        (fun h => boundaryHeightDifferenceSq u (0 : Vertex n) h.1) ≤
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq u (0 : Vertex n) h.1) := by
  letI := isEmpty_positiveBoundaryHeight_doubleWiring_right_origin B u
  rw [positiveBoundaryHeightAverage_eq_zero_of_isEmpty]
  exact positiveBoundaryHeightAverage_differenceSq_nonneg B u 0

/-- The diagonal observable is identically zero. -/
lemma boundaryHeightDifferenceSq_self {n : ℕ} [NeZero n]
    (u : Vertex n) (h : TorusHeight n) : boundaryHeightDifferenceSq u u h = 0 := by
  simp [boundaryHeightDifferenceSq]

/-- Every sector has zero diagonal average, including both empty-sector `0/0`
and nonempty-sector cases. -/
lemma positiveBoundaryHeightAverage_self {n : ℕ} [NeZero n]
    (B : Set (Vertex n)) (u : Vertex n) :
    positiveBoundaryHeightAverage B
      (fun h => boundaryHeightDifferenceSq u u h.1) = 0 := by
  unfold positiveBoundaryHeightAverage
  exact Finset.expect_eq_zero (fun h _ => boundaryHeightDifferenceSq_self u h.1)

/-- The original old-law diagonal equality holds in every modulus and for every
initial positive boundary. -/
theorem positiveBoundaryHeightAverage_doubleWiring_eq_old_self
    {n : ℕ} [NeZero n] (B : Set (Vertex n)) (u : Vertex n) :
    positiveBoundaryHeightAverage (doubleWiredBoundary B u u)
        (fun h => boundaryHeightDifferenceSq u u h.1) =
      positiveBoundaryHeightAverage B
        (fun h => boundaryHeightDifferenceSq u u h.1) := by
  rw [positiveBoundaryHeightAverage_self, positiveBoundaryHeightAverage_self]

end
end GeneralZeroAdjacent
end SquareIce.TorusLimit
