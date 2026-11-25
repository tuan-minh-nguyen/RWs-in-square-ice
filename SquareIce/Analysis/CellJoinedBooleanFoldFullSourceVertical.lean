/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldBothAxisResponse
import SquareIce.Analysis.CellJoinedBooleanFoldFullSource

/-!
# Full-source vertical dual of the Boolean fold

Column summation by parts gives the exact vertical counterpart of the existing
row/right-boundary dictionary. Subtracting the vertically constant top
boundary source leaves the column-prefix/source-gradient dual. The vertical
Poincare response estimate applies directly to this corrected source. No
boundary mass is asserted to vanish and no physical source equation is used.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private lemma sum_range_succ_summation_by_parts_vertical (N : ℕ) (a s : ℕ → ℝ) :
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

/-- Weighted prefix mass of the antisymmetric fold on one vertical column. -/
def joinedFoldColumnPrefix (U : Rect) (fminus fplus : Vertex U → ℝ)
    (i : Fin (U.m + 1)) (j : Fin U.n) : ℝ :=
  ∑ k : Fin (j.val + 1),
    coordWeight U.n (Fin.castLE (by omega) k) *
      joinedFoldDifference U fminus fplus (i, Fin.castLE (by omega) k)

/-- Complete weighted mass of the antisymmetric fold on one vertical column. -/
def joinedFoldColumnMass (U : Rect) (fminus fplus : Vertex U → ℝ)
    (i : Fin (U.m + 1)) : ℝ :=
  ∑ j : Fin (U.n + 1), coordWeight U.n j *
    joinedFoldDifference U fminus fplus (i, j)

/-- The source made vertically constant by its literal top-boundary value. -/
def joinedFoldTopSource (U : Rect) (s : Vertex U → ℝ) : Vertex U → ℝ :=
  fun x => s (x.1, Fin.last U.n)

/-- Normalized cumulative-fold/source-gradient vertical dual, with the
summation-by-parts negative sign included. -/
def joinedFoldVerticalDual (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) : ℝ :=
  -(area U)⁻¹ * ∑ i : Fin (U.m + 1), coordWeight U.m i *
    ∑ j : Fin U.n, joinedFoldColumnPrefix U fminus fplus i j *
      gradient U s (Sum.inr (i, j))

/-- Exact normalized top-boundary term omitted by the vertical dual. -/
def joinedFoldTopBoundaryDual (U : Rect) (fminus fplus : Vertex U → ℝ)
    (s : Vertex U → ℝ) : ℝ :=
  (area U)⁻¹ * ∑ i : Fin (U.m + 1), coordWeight U.m i *
    joinedFoldColumnMass U fminus fplus i * s (i, Fin.last U.n)

private lemma joinedFold_column_summation_by_parts (U : Rect)
    (fminus fplus s : Vertex U → ℝ) (i : Fin (U.m + 1)) :
    (∑ j : Fin (U.n + 1), coordWeight U.n j *
      joinedFoldDifference U fminus fplus (i, j) * s (i, j)) =
      -(∑ j : Fin U.n, joinedFoldColumnPrefix U fminus fplus i j *
        gradient U s (Sum.inr (i, j))) +
      joinedFoldColumnMass U fminus fplus i * s (i, Fin.last U.n) := by
  let a : ℕ → ℝ := fun k => if hk : k < U.n + 1 then
    coordWeight U.n (⟨k, hk⟩ : Fin (U.n + 1)) *
      joinedFoldDifference U fminus fplus (i, ⟨k, hk⟩) else 0
  let sf : ℕ → ℝ := fun k => if hk : k < U.n + 1 then s (i, ⟨k, hk⟩) else 0
  have hleft :
      (∑ j : Fin (U.n + 1), coordWeight U.n j *
        joinedFoldDifference U fminus fplus (i, j) * s (i, j)) =
        ∑ j ∈ Finset.range (U.n + 1), a j * sf j := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < U.n + 1 := Finset.mem_range.mp hk
    simp only [a, sf, hk', dif_pos]
  have hmass : joinedFoldColumnMass U fminus fplus i =
      ∑ j ∈ Finset.range (U.n + 1), a j := by
    unfold joinedFoldColumnMass
    rw [Finset.sum_fin_eq_sum_range]
  have hprefix (j : Fin U.n) : joinedFoldColumnPrefix U fminus fplus i j =
      ∑ k ∈ Finset.range (j.val + 1), a k := by
    unfold joinedFoldColumnPrefix
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < j.val + 1 := Finset.mem_range.mp hk
    have hkn : k < U.n + 1 := by omega
    simp only [a, hk', hkn, dif_pos, Fin.castLE]
  have hgrad :
      (∑ j : Fin U.n, joinedFoldColumnPrefix U fminus fplus i j *
        gradient U s (Sum.inr (i, j))) =
        ∑ j ∈ Finset.range U.n, (∑ k ∈ Finset.range (j + 1), a k) *
          (sf (j + 1) - sf j) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < U.n := Finset.mem_range.mp hj
    have hjs : j + 1 < U.n + 1 := by omega
    have hj0 : j < U.n + 1 := by omega
    have hsucc : Fin.succ (⟨j, hj'⟩ : Fin U.n) =
        (⟨j + 1, hjs⟩ : Fin (U.n + 1)) := by
      apply Fin.ext
      rfl
    have hcast : Fin.castSucc (⟨j, hj'⟩ : Fin U.n) =
        (⟨j, hj0⟩ : Fin (U.n + 1)) := by
      apply Fin.ext
      rfl
    simp only [hj', dif_pos, hprefix, gradient_v, sf, hjs, hj0]
    rw [hsucc, hcast]
  have hlast : sf U.n = s (i, Fin.last U.n) := by
    simp [sf, Fin.last]
  have h := sum_range_succ_summation_by_parts_vertical U.n a sf
  rw [hlast] at h
  rw [hleft, hgrad, hmass]
  exact h

private lemma foldResponseDifference_eq_two_differenceInner_vertical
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

/-- Exact full-source response decomposition in the vertical direction. -/
theorem joinedFold_responseDifference_eq_verticalDual_add_topBoundary
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus s - vertexInner U fplus s =
      2 * (joinedFoldVerticalDual U fminus fplus s +
        joinedFoldTopBoundaryDual U fminus fplus s) := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  have hsum :
      (∑ x : Vertex U, vertexWeight U x * d x * s x) =
        ∑ i : Fin (U.m + 1), coordWeight U.m i *
          (-(∑ j : Fin U.n, joinedFoldColumnPrefix U fminus fplus i j *
              gradient U s (Sum.inr (i, j))) +
            joinedFoldColumnMass U fminus fplus i * s (i, Fin.last U.n)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j : Fin (U.n + 1), vertexWeight U (i, j) * d (i, j) * s (i, j)) =
          coordWeight U.m i * ∑ j : Fin (U.n + 1), coordWeight U.n j *
            joinedFoldDifference U fminus fplus (i, j) * s (i, j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [d]
        unfold vertexWeight
        ring_nf
      _ = _ := by rw [joinedFold_column_summation_by_parts]
  have hdual : vertexInner U d s =
      joinedFoldVerticalDual U fminus fplus s +
        joinedFoldTopBoundaryDual U fminus fplus s := by
    unfold vertexInner joinedFoldVerticalDual joinedFoldTopBoundaryDual
    rw [hsum]
    simp_rw [mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring_nf
  rw [foldResponseDifference_eq_two_differenceInner_vertical]
  exact congrArg (2 * ·) hdual

private lemma verticalDual_sub_topSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) :
    joinedFoldVerticalDual U fminus fplus
      (fun x => s x - joinedFoldTopSource U s x) =
    joinedFoldVerticalDual U fminus fplus s := by
  have hgrad (i : Fin (U.m + 1)) (j : Fin U.n) :
      gradient U (fun x => s x - joinedFoldTopSource U s x) (Sum.inr (i, j)) =
        gradient U s (Sum.inr (i, j)) := by
    simp only [gradient_v, joinedFoldTopSource]
    ring_nf
  unfold joinedFoldVerticalDual
  simp_rw [hgrad]

private lemma topBoundaryDual_sub_topSource (U : Rect)
    (fminus fplus s : Vertex U → ℝ) :
    joinedFoldTopBoundaryDual U fminus fplus
      (fun x => s x - joinedFoldTopSource U s x) = 0 := by
  unfold joinedFoldTopBoundaryDual joinedFoldTopSource
  simp

/-- Subtracting the vertically constant top-boundary source leaves exactly the
column-prefix/source-gradient dual. -/
theorem joinedFold_responseDifference_topCorrected_eq_verticalDual
    (U : Rect) (fminus fplus s : Vertex U → ℝ) :
    vertexInner U fminus (fun x => s x - joinedFoldTopSource U s x) -
        vertexInner U fplus (fun x => s x - joinedFoldTopSource U s x) =
      2 * joinedFoldVerticalDual U fminus fplus s := by
  rw [joinedFold_responseDifference_eq_verticalDual_add_topBoundary,
    verticalDual_sub_topSource, topBoundaryDual_sub_topSource]
  ring_nf

/-- Vertical-energy/source estimate for the top-extension-corrected source.
Only the vertical part of the antisymmetric gradient energy is needed. -/
theorem joinedFold_topCorrected_response_sq_le_four_height_sq_verticalEnergy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (2 * joinedFoldVerticalDual U fminus fplus s) ^ 2 ≤
      4 * (U.n : ℝ) ^ 2 * joinedFoldVerticalEnergy U fminus fplus *
        vertexInner U (fun x => s x - joinedFoldTopSource U s x)
          (fun x => s x - joinedFoldTopSource U s x) := by
  rw [← joinedFold_responseDifference_topCorrected_eq_verticalDual]
  exact joinedFold_responseDifference_sq_le_four_height_sq_verticalEnergy
    U fminus fplus (fun x => s x - joinedFoldTopSource U s x) h

end

end SquareIce.CellGrid.Rect
