/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFold

/-!
# Dual source response of the Boolean fold

For a boundary-compatible pair, the difference of its two weighted pairings
with an arbitrary source sees only the antisymmetric half-difference `D`.
Weighted Cauchy--Schwarz and the native zero-boundary Poincare estimate for
`D` give a dual energy/source estimate. The symmetric component, including
its arbitrary common boundary datum, is not replaced by a zero-boundary
function. The factor `4` in the squared estimate is the exact factor `2`
between the copy discrepancy and `D`.

An arbitrary-positive-parameter absorption form is also proved. These are
fixed-cell analytic estimates, not source recurrence closure, Moser iteration,
or a changing-cell statistical estimate.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private lemma weighted_vertex_pairing_sq_le {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * f i * g i) ^ 2 ≤
      (∑ i, w i * f i * f i) * (∑ i, w i * g i * g i) := by
  let a : ι → ℝ := fun i => Real.sqrt (w i) * f i
  let b : ι → ℝ := fun i => Real.sqrt (w i) * g i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hleft : (∑ i, w i * f i * g i) = ∑ i, a i * b i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a, b]
    calc
      w i * f i * g i =
          (Real.sqrt (w i) * Real.sqrt (w i)) * (f i * g i) := by
        rw [Real.mul_self_sqrt (hw i)]
        ring
      _ = _ := by ring
  have hfirst : (∑ i, a i ^ 2) = ∑ i, w i * f i * f i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  have hsecond : (∑ i, b i ^ 2) = ∑ i, w i * g i * g i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  rw [hleft, ← hfirst, ← hsecond]
  exact hcs

private lemma vertexInner_self_nonneg' (U : Rect) (f : Vertex U → ℝ) :
    0 ≤ vertexInner U f f := by
  unfold vertexInner
  apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  simpa only [mul_assoc] using
    mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (f x))

private lemma foldResponseDifference_eq_two_differenceInner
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
    ring
  unfold vertexInner
  rw [← mul_sub, hsum]
  ring

/-- The squared copy-response discrepancy is controlled by the actual weighted
gradient norm of the antisymmetric fold and the arbitrary source norm. No
condition is imposed on the symmetric fold or its common boundary values. -/
theorem joinedFold_responseDifference_sq_le_four_width_sq_energy
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) :
    (vertexInner U fminus s - vertexInner U fplus s) ^ 2 ≤
      4 * (U.m : ℝ) ^ 2 *
        edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
          (gradient U (joinedFoldDifference U fminus fplus)) *
        vertexInner U s s := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  have hcs := weighted_vertex_pairing_sq_le
    (fun x : Vertex U => vertexWeight U x) d s
    (fun x => (vertexWeight_pos U x).le)
  have hp := joinedFoldDifference_vertexSq_le_width_sq_energy U fminus fplus h
  have hs : 0 ≤ ∑ x : Vertex U, vertexWeight U x * s x * s x := by
    apply Finset.sum_nonneg
    intro x _
    simpa only [mul_assoc] using
      mul_nonneg (vertexWeight_pos U x).le (mul_self_nonneg (s x))
  have hp' :
      (∑ x : Vertex U, vertexWeight U x * d x * d x) ≤
        (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U d) := by
    exact hp
  have hmul := mul_le_mul_of_nonneg_right hp' hs
  have hquad :
      (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 ≤
        4 * (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U d) *
          (∑ x : Vertex U, vertexWeight U x * s x * s x) := by
    dsimp only [d] at hcs ⊢
    nlinarith
  rw [foldResponseDifference_eq_two_differenceInner]
  unfold vertexInner edgeInner
  change (2 * ((area U)⁻¹ * ∑ x : Vertex U,
      vertexWeight U x * d x * s x)) ^ 2 ≤ _
  calc
    (2 * ((area U)⁻¹ * ∑ x : Vertex U,
        vertexWeight U x * d x * s x)) ^ 2 =
        ((area U)⁻¹) ^ 2 *
          (2 * ∑ x : Vertex U, vertexWeight U x * d x * s x) ^ 2 := by ring
    _ ≤ ((area U)⁻¹) ^ 2 *
        (4 * (U.m : ℝ) ^ 2 * unnormalizedEnergy U (gradient U d) *
          (∑ x : Vertex U, vertexWeight U x * s x * s x)) :=
      mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    _ = 4 * (U.m : ℝ) ^ 2 *
        ((area U)⁻¹ * ∑ e : Edge U,
          edgeWeight U e * gradient U d e * gradient U d e) *
        ((area U)⁻¹ * ∑ x : Vertex U,
          vertexWeight U x * s x * s x) := by
      unfold unnormalizedEnergy
      ring

/-- Arbitrary-positive-parameter source absorption for the copy-response
discrepancy. The two terms are respectively the exact normalized gradient
energy of `D` and the normalized source moment, with no deletion of either. -/
theorem abs_joinedFold_responseDifference_le_scaled_energy_add_source
    (U : Rect) (fminus fplus s : Vertex U → ℝ)
    (h : BoundaryAgree U fminus fplus) {ε : ℝ} (hε : 0 < ε) :
    |vertexInner U fminus s - vertexInner U fplus s| ≤
      ε * edgeInner U (gradient U (joinedFoldDifference U fminus fplus))
          (gradient U (joinedFoldDifference U fminus fplus)) +
        (U.m : ℝ) ^ 2 / ε * vertexInner U s s := by
  let d : Vertex U → ℝ := joinedFoldDifference U fminus fplus
  let E : ℝ := edgeInner U (gradient U d) (gradient U d)
  let S : ℝ := vertexInner U s s
  let r : ℝ := vertexInner U fminus s - vertexInner U fplus s
  have hsq : r ^ 2 ≤ 4 * (U.m : ℝ) ^ 2 * E * S := by
    exact joinedFold_responseDifference_sq_le_four_width_sq_energy U fminus fplus s h
  have hE : 0 ≤ E := edgeInner_self_nonneg U (gradient U d)
  have hS : 0 ≤ S := vertexInner_self_nonneg' U s
  have hm : 0 ≤ (U.m : ℝ) ^ 2 / ε :=
    div_nonneg (sq_nonneg _) hε.le
  have hright : 0 ≤ ε * E + (U.m : ℝ) ^ 2 / ε * S :=
    add_nonneg (mul_nonneg hε.le hE) (mul_nonneg hm hS)
  apply abs_le_of_sq_le_sq _ hright
  have hε0 : ε ≠ 0 := hε.ne'
  have hyoung :
      4 * (U.m : ℝ) ^ 2 * E * S ≤
        (ε * E + (U.m : ℝ) ^ 2 / ε * S) ^ 2 := by
    have hsquare : 0 ≤ (ε * E - (U.m : ℝ) ^ 2 / ε * S) ^ 2 := sq_nonneg _
    have hid :
        (ε * E + (U.m : ℝ) ^ 2 / ε * S) ^ 2 -
            (ε * E - (U.m : ℝ) ^ 2 / ε * S) ^ 2 =
          4 * (U.m : ℝ) ^ 2 * E * S := by
      field_simp [hε0]
      ring
    nlinarith
  exact hsq.trans hyoung

end

end SquareIce.CellGrid.Rect
