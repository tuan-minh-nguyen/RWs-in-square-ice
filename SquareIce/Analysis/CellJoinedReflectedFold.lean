/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The reflection/fibre mechanism is adapted from
`nitromannitol/Percolation-Cluster-Homogenization`, revision
`14d0d209af3261da9a24da0e3f41426c69237885`, file
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean`,
Apache 2.0, upstream Lean 4.32.0.  This is native source re-elaboration for the
weighted SquareIce rectangle, not an import of upstream declarations.
-/
import SquareIce.Analysis.CellJoinedBooleanFold

/-!
# Reflected folds of the native weighted finite cell

A rectangle with `N` vertices in a coordinate is embedded as the middle of
`3*N` vertices.  Reflection identifies the three copies in each coordinate.
The unweighted fibre cardinal is at most nine.  The native endpoint half
weights are retained: a source weight is at most twice its folded target
weight, so the sharp-free-cube proof is upgraded to a weighted factor `36 = 9*4`.
No claim of Moser iteration, changing-cell statistics, or QIP is made.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
noncomputable section

/-- The native rectangle with three reflected copies of every coordinate of
`U`.  If `U` has `m+1` vertices horizontally, its triple has `3*(m+1)`. -/
def reflectedTriple (U : Rect) : Rect where
  m := 3 * (U.m + 1) - 1
  n := 3 * (U.n + 1) - 1
  hm := by omega
  hn := by omega

/-- One-coordinate reflection from the left, middle, or right copy onto the
middle copy.  The form is valid on the native finite range `< 3*N`. -/
def foldCoord (N x : ℕ) : ℕ :=
  if x < N then N - 1 - x else if x < 2 * N then x - N else 3 * N - 1 - x

theorem foldCoord_lt {N x : ℕ} (hN : 0 < N) (hx : x < (3 * N - 1) + 1) :
    foldCoord N x < N := by
  unfold foldCoord
  split_ifs <;> omega

/-- The two-dimensional reflection on literal native cell vertices. -/
def foldVertex (U : Rect) (x : Vertex (reflectedTriple U)) : Vertex U :=
  (⟨foldCoord (U.m + 1) x.1.val, foldCoord_lt (by omega) x.1.isLt⟩,
   ⟨foldCoord (U.n + 1) x.2.val, foldCoord_lt (by omega) x.2.isLt⟩)

@[simp] lemma foldVertex_fst_val (U : Rect) (x : Vertex (reflectedTriple U)) :
    (foldVertex U x).1.val = foldCoord (U.m + 1) x.1.val := rfl

@[simp] lemma foldVertex_snd_val (U : Rect) (x : Vertex (reflectedTriple U)) :
    (foldVertex U x).2.val = foldCoord (U.n + 1) x.2.val := rfl

private def leftCandidate (N w : ℕ) : ℕ := N - 1 - w
private def middleCandidate (N w : ℕ) : ℕ := N + w
private def rightCandidate (N w : ℕ) : ℕ := 3 * N - 1 - w

private lemma leftCandidate_lt {N w : ℕ} (hN : 0 < N) (hw : w < N) :
    leftCandidate N w < (3 * N - 1) + 1 := by
  unfold leftCandidate
  omega

private lemma middleCandidate_lt {N w : ℕ} (hN : 0 < N) (hw : w < N) :
    middleCandidate N w < (3 * N - 1) + 1 := by
  unfold middleCandidate
  omega

private lemma rightCandidate_lt {N w : ℕ} (hN : 0 < N) (hw : w < N) :
    rightCandidate N w < (3 * N - 1) + 1 := by
  unfold rightCandidate
  omega

private def coordCandidates {N : ℕ} (w : Fin N) : Finset (Fin ((3 * N - 1) + 1)) :=
  {⟨leftCandidate N w.val, leftCandidate_lt (Fin.pos_iff_nonempty.mpr ⟨w⟩) w.isLt⟩,
   ⟨middleCandidate N w.val, middleCandidate_lt (Fin.pos_iff_nonempty.mpr ⟨w⟩) w.isLt⟩,
   ⟨rightCandidate N w.val, rightCandidate_lt (Fin.pos_iff_nonempty.mpr ⟨w⟩) w.isLt⟩}

private lemma mem_coordCandidates_of_foldCoord_eq {N x w : ℕ}
    (hN : 0 < N) (hw : w < N) (hx : x < (3 * N - 1) + 1)
    (h : foldCoord N x = w) :
    x = leftCandidate N w ∨ x = middleCandidate N w ∨ x = rightCandidate N w := by
  unfold foldCoord at h
  unfold leftCandidate middleCandidate rightCandidate
  split_ifs at h <;> omega

private lemma foldCoord_candidates (N : ℕ) (w : Fin N) :
    (coordCandidates w).card ≤ 3 := Finset.card_le_three

/-- Every planar fold fibre has at most `3^2 = 9` native vertices. -/
theorem card_foldVertex_fiber_le (U : Rect) (w : Vertex U) :
    (Finset.univ.filter fun x : Vertex (reflectedTriple U) => foldVertex U x = w).card ≤ 9 := by
  classical
  let sx : Finset (Fin ((reflectedTriple U).m + 1)) := coordCandidates w.1
  let sy : Finset (Fin ((reflectedTriple U).n + 1)) := coordCandidates w.2
  have hsub : (Finset.univ.filter fun x : Vertex (reflectedTriple U) => foldVertex U x = w) ⊆
      sx ×ˢ sy := by
    intro x hx
    have hfold := (Finset.mem_filter.1 hx).2
    have hx1 : foldCoord (U.m + 1) x.1.val = w.1.val := by
      exact congrArg (fun z : Vertex U => z.1.val) hfold
    have hx2 : foldCoord (U.n + 1) x.2.val = w.2.val := by
      exact congrArg (fun z : Vertex U => z.2.val) hfold
    have h1 := mem_coordCandidates_of_foldCoord_eq (by omega) w.1.isLt x.1.isLt hx1
    have h2 := mem_coordCandidates_of_foldCoord_eq (by omega) w.2.isLt x.2.isLt hx2
    simp only [Finset.mem_product]
    constructor
    · change x.1 ∈ coordCandidates w.1
      unfold coordCandidates
      rcases h1 with h | h | h
      · apply Finset.mem_insert.mpr
        apply Or.inl
        apply Fin.ext
        exact h
      · apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_insert.mpr
        apply Or.inl
        apply Fin.ext
        exact h
      · apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_singleton.mpr
        apply Fin.ext
        exact h
    · change x.2 ∈ coordCandidates w.2
      unfold coordCandidates
      rcases h2 with h | h | h
      · apply Finset.mem_insert.mpr
        apply Or.inl
        apply Fin.ext
        exact h
      · apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_insert.mpr
        apply Or.inl
        apply Fin.ext
        exact h
      · apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_insert.mpr
        apply Or.inr
        apply Finset.mem_singleton.mpr
        apply Fin.ext
        exact h
  calc
    _ ≤ (sx ×ˢ sy).card := Finset.card_le_card hsub
    _ = sx.card * sy.card := Finset.card_product sx sy
    _ ≤ 3 * 3 := Nat.mul_le_mul (foldCoord_candidates _ _) (foldCoord_candidates _ _)
    _ = 9 := by norm_num

/-- Native endpoint weights lie between `1/2` and `1`, independently of the
cell size.  This inequality is deliberately not the unweighted free-cube step. -/
theorem coordWeight_le_two_coordWeight (N M : ℕ) (i : Fin (N + 1)) (j : Fin (M + 1)) :
    coordWeight N i ≤ 2 * coordWeight M j := by
  have hi := coordWeight_le_one i
  have hj : (1 : ℝ) / 2 ≤ coordWeight M j := by
    unfold coordWeight
    split <;> norm_num
  linarith

private lemma vertexWeight_fold_le_four (U : Rect) (x : Vertex (reflectedTriple U)) :
    vertexWeight (reflectedTriple U) x ≤ 4 * vertexWeight U (foldVertex U x) := by
  have h1 := coordWeight_le_two_coordWeight (reflectedTriple U).m U.m x.1 (foldVertex U x).1
  have h2 := coordWeight_le_two_coordWeight (reflectedTriple U).n U.n x.2 (foldVertex U x).2
  unfold vertexWeight
  calc
    _ ≤ (2 * coordWeight U.m (foldVertex U x).1) * coordWeight (reflectedTriple U).n x.2 :=
      mul_le_mul_of_nonneg_right h1 (coordWeight_pos _).le
    _ ≤ (2 * coordWeight U.m (foldVertex U x).1) *
        (2 * coordWeight U.n (foldVertex U x).2) :=
      mul_le_mul_of_nonneg_left h2
        (mul_nonneg (by norm_num) (coordWeight_pos _).le)
    _ = _ := by ring

/-- Weighted folded second moment on the literal native triple rectangle.
Endpoint half weights double each coordinate contribution, hence `9*4 = 36`.
The target is the native `orderedVertexMoment`, not an unweighted cube sum. -/
theorem orderedVertexMoment_fold_le_36 (U : Rect) (f : Vertex U → ℝ) :
    orderedVertexMoment (vertexWeight (reflectedTriple U)) (fun x => f (foldVertex U x)) ≤
      36 * orderedVertexMoment (vertexWeight U) f := by
  classical
  rw [orderedVertexMoment, orderedVertexMoment,
    ← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Vertex (reflectedTriple U))))
      (t := (Finset.univ : Finset (Vertex U))) (g := foldVertex U)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have hcard := card_foldVertex_fiber_le U w
  calc
    (∑ x ∈ Finset.univ with foldVertex U x = w,
        vertexWeight (reflectedTriple U) x * f (foldVertex U x) ^ 2) =
        ∑ x ∈ Finset.univ with foldVertex U x = w,
          vertexWeight (reflectedTriple U) x * f w ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.1 hx).2]
    _ ≤ ∑ x ∈ Finset.univ with foldVertex U x = w,
        (4 * vertexWeight U w) * f w ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have hw := vertexWeight_fold_le_four U x
      have heq : foldVertex U x = w := (Finset.mem_filter.1 hx).2
      rw [heq] at hw
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = ((Finset.univ.filter fun x : Vertex (reflectedTriple U) => foldVertex U x = w).card : ℝ) *
        ((4 * vertexWeight U w) * f w ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) * ((4 * vertexWeight U w) * f w ^ 2) := by
      apply mul_le_mul_of_nonneg_right _
        (mul_nonneg (mul_nonneg (by norm_num) (vertexWeight_pos _ _).le) (sq_nonneg _))
      exact_mod_cast hcard
    _ = 36 * (vertexWeight U w * f w ^ 2) := by ring

end

end SquareIce.CellGrid.Rect
