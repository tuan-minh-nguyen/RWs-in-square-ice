/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldDualResponse

/-!
# Full-source horizontal dual of the Boolean fold

Discrete summation by parts writes the response of the antisymmetric Boolean
fold as a horizontal source-gradient pairing and an exact right-boundary
correction. The correction retains the complete weighted row mass of the
antisymmetric fold; it is not zero for a general zero-boundary fold. The
symmetric fold and its arbitrary common boundary datum are untouched.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private lemma sum_range_succ_summation_by_parts (N : ℕ) (a s : ℕ → ℝ) :
    (∑ i ∈ Finset.range (N + 1), a i * s i) =
      -(∑ i ∈ Finset.range N, (∑ k ∈ Finset.range (i + 1), a k) *
        (s (i + 1) - s i)) +
      (∑ i ∈ Finset.range (N + 1), a i) * s N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hL := Finset.sum_range_succ (fun i => a i * s i) (N + 1)
      have hG := Finset.sum_range_succ
        (fun i => (∑ k ∈ Finset.range (i + 1), a k) * (s (i + 1) - s i)) N
      have hA := Finset.sum_range_succ a (N + 1)
      rw [hL, hG, hA, ih]
      ring_nf

/-- Weighted prefix mass of the antisymmetric fold on one horizontal row. -/
def joinedFoldRowPrefix (U : Rect) (fminus fplus : Vertex U → ℝ)
    (i : Fin U.m) (j : Fin (U.n + 1)) : ℝ :=
  ∑ k : Fin (i.val + 1),
    coordWeight U.m (Fin.castLE (by omega) k) *
      joinedFoldDifference U fminus fplus (Fin.castLE (by omega) k, j)

/-- Complete weighted mass of the antisymmetric fold on one horizontal row. -/
def joinedFoldRowMass (U : Rect) (fminus fplus : Vertex U → ℝ)
    (j : Fin (U.n + 1)) : ℝ :=
  ∑ i : Fin (U.m + 1), coordWeight U.m i *
    joinedFoldDifference U fminus fplus (i, j)

/-- The source made horizontally constant by its literal right-boundary value. -/
def joinedFoldRightSource (U : Rect) (s : Vertex U → ℝ) : Vertex U → ℝ :=
  fun x => s (Fin.last U.m, x.2)

/-- Normalized cumulative-fold/source-gradient dual, with the summation-by-parts
negative sign already included. -/
def joinedFoldHorizontalDual (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) : ℝ :=
  -(area U)⁻¹ * ∑ j : Fin (U.n + 1), coordWeight U.n j *
    ∑ i : Fin U.m, joinedFoldRowPrefix U fminus fplus i j *
      gradient U s (Sum.inl (i, j))

/-- Exact normalized right-boundary term omitted by the gradient-only dual. -/
def joinedFoldRightBoundaryDual (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * ∑ j : Fin (U.n + 1), coordWeight U.n j *
    joinedFoldRowMass U fminus fplus j * s (Fin.last U.m, j)

private lemma joinedFold_row_summation_by_parts (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (j : Fin (U.n + 1)) :
    (∑ i : Fin (U.m + 1), coordWeight U.m i *
      joinedFoldDifference U fminus fplus (i, j) * s (i, j)) =
      -(∑ i : Fin U.m, joinedFoldRowPrefix U fminus fplus i j *
        gradient U s (Sum.inl (i, j))) +
      joinedFoldRowMass U fminus fplus j * s (Fin.last U.m, j) := by
  let a : ℕ → ℝ := fun k => if hk : k < U.m + 1 then
    coordWeight U.m (⟨k, hk⟩ : Fin (U.m + 1)) *
      joinedFoldDifference U fminus fplus (⟨k, hk⟩, j) else 0
  let sf : ℕ → ℝ := fun k => if hk : k < U.m + 1 then s (⟨k, hk⟩, j) else 0
  have hleft :
      (∑ i : Fin (U.m + 1), coordWeight U.m i *
        joinedFoldDifference U fminus fplus (i, j) * s (i, j)) =
        ∑ i ∈ Finset.range (U.m + 1), a i * sf i := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < U.m + 1 := Finset.mem_range.mp hk
    simp only [a, sf, hk', dif_pos]
  have hmass : joinedFoldRowMass U fminus fplus j =
      ∑ i ∈ Finset.range (U.m + 1), a i := by
    unfold joinedFoldRowMass
    rw [Finset.sum_fin_eq_sum_range]
  have hprefix (i : Fin U.m) : joinedFoldRowPrefix U fminus fplus i j =
      ∑ k ∈ Finset.range (i.val + 1), a k := by
    unfold joinedFoldRowPrefix
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < i.val + 1 := Finset.mem_range.mp hk
    have hkm : k < U.m + 1 := by omega
    simp only [a, hk', hkm, dif_pos, Fin.castLE]
  have hgrad :
      (∑ i : Fin U.m, joinedFoldRowPrefix U fminus fplus i j *
        gradient U s (Sum.inl (i, j))) =
        ∑ i ∈ Finset.range U.m, (∑ k ∈ Finset.range (i + 1), a k) *
          (sf (i + 1) - sf i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < U.m := Finset.mem_range.mp hi
    have his : i + 1 < U.m + 1 := by omega
    have hi0 : i < U.m + 1 := by omega
    have hsucc : Fin.succ (⟨i, hi'⟩ : Fin U.m) =
        (⟨i + 1, his⟩ : Fin (U.m + 1)) := by
      apply Fin.ext
      rfl
    have hcast : Fin.castSucc (⟨i, hi'⟩ : Fin U.m) =
        (⟨i, hi0⟩ : Fin (U.m + 1)) := by
      apply Fin.ext
      rfl
    simp only [hi', dif_pos, hprefix, gradient_h, sf, his, hi0]
    rw [hsucc, hcast]
  have hlast : sf U.m = s (Fin.last U.m, j) := by
    simp [sf, Fin.last]
  have h := sum_range_succ_summation_by_parts U.m a sf
  rw [hlast] at h
  rw [hleft, hgrad, hmass]
  exact h


private lemma foldResponseDifference_eq_two_differenceInner'
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus s - vertexInner U fplus s =
      2 * vertexInner U (joinedFoldDifference U fminus fplus) s := by
  have hsum :
      (∑ x, vertexWeight U x * fminus x * s x) -
          (∑ x, vertexWeight U x * fplus x * s x) =
        2 * ∑ x, vertexWeight U x * joinedFoldDifference U fminus fplus x * s x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold joinedFoldDifference
    ring_nf
  unfold vertexInner
  rw [← mul_sub, hsum]
  ring_nf

/-- Exact full-source response decomposition. The first summand pairs weighted
row prefixes of `D` with the horizontal source gradient; the second is the
complete row-mass pairing with the literal right boundary of the source. -/
theorem joinedFold_responseDifference_eq_horizontalDual_add_rightBoundary
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus s - vertexInner U fplus s =
      2 * (joinedFoldHorizontalDual U fminus fplus s +
        joinedFoldRightBoundaryDual U fminus fplus s) := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  have hsum :
      (∑ x : Vertex U, vertexWeight U x * d x * s x) =
        ∑ j : Fin (U.n + 1), coordWeight U.n j *
          (-(∑ i : Fin U.m, joinedFoldRowPrefix U fminus fplus i j *
              gradient U s (Sum.inl (i, j))) +
            joinedFoldRowMass U fminus fplus j * s (Fin.last U.m, j)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∑ i : Fin (U.m + 1), vertexWeight U (i, j) * d (i, j) * s (i, j)) =
          coordWeight U.n j * ∑ i : Fin (U.m + 1), coordWeight U.m i *
            joinedFoldDifference U fminus fplus (i, j) * s (i, j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [d]
        unfold vertexWeight
        ring_nf
      _ = _ := by rw [joinedFold_row_summation_by_parts]
  have hdual : vertexInner U d s =
      joinedFoldHorizontalDual U fminus fplus s +
        joinedFoldRightBoundaryDual U fminus fplus s := by
    unfold vertexInner joinedFoldHorizontalDual joinedFoldRightBoundaryDual
    rw [hsum]
    simp_rw [mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring_nf
  rw [foldResponseDifference_eq_two_differenceInner']
  exact congrArg (2 * ·) hdual

private lemma horizontalDual_sub_rightSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) :
    joinedFoldHorizontalDual U fminus fplus
      (fun x => s x - joinedFoldRightSource U s x) =
    joinedFoldHorizontalDual U fminus fplus s := by
  have hgrad (i : Fin U.m) (j : Fin (U.n + 1)) :
      gradient U (fun x => s x - joinedFoldRightSource U s x) (Sum.inl (i, j)) =
        gradient U s (Sum.inl (i, j)) := by
    simp only [gradient_h, joinedFoldRightSource]
    ring_nf
  unfold joinedFoldHorizontalDual
  simp_rw [hgrad]

private lemma rightBoundaryDual_sub_rightSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) :
    joinedFoldRightBoundaryDual U fminus fplus
      (fun x => s x - joinedFoldRightSource U s x) = 0 := by
  unfold joinedFoldRightBoundaryDual joinedFoldRightSource
  simp

/-- Subtracting the horizontally constant right-boundary source leaves exactly
the cumulative-fold/source-gradient dual. No boundary term is discarded. -/
theorem joinedFold_responseDifference_rightCorrected_eq_horizontalDual
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus (fun x => s x - joinedFoldRightSource U s x) -
        vertexInner U fplus (fun x => s x - joinedFoldRightSource U s x) =
      2 * joinedFoldHorizontalDual U fminus fplus s := by
  rw [joinedFold_responseDifference_eq_horizontalDual_add_rightBoundary,
    horizontalDual_sub_rightSource, rightBoundaryDual_sub_rightSource]
  ring_nf

/-- The existing energy/source estimate for the right-extension-corrected
source. This is a corollary of the new exact dual identity and the Wave 90
bound, not a replacement for that bound or an equality of minimizers. -/
theorem joinedFold_rightCorrected_response_sq_le_four_width_sq_energy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (2 * joinedFoldHorizontalDual U fminus fplus s) ^ 2 ≤
      4 * (U.m : ℝ) ^ 2 *
        edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
          (gradient U (joinedFoldDifference U fminus fplus)) *
        vertexInner U (fun x => s x - joinedFoldRightSource U s x)
          (fun x => s x - joinedFoldRightSource U s x) := by
  rw [← joinedFold_responseDifference_rightCorrected_eq_horizontalDual]
  exact joinedFold_responseDifference_sq_le_four_width_sq_energy
    U fminus fplus (fun x => s x - joinedFoldRightSource U s x) h

end

end SquareIce.CellGrid.Rect
