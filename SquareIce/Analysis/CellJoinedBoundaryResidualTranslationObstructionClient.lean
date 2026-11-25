/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualTranslationObstruction

/-! A changing positive-field client: identical source, unbounded residual gap. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private def verticalField (U : Rect) (c : ℝ) (x : Vertex U) : ℝ :=
  c + (x.2.val : ℝ)

private def verticalPair (U : Rect) (c : ℝ) : JoinedVertex U → ℝ :=
  pairToJoined U (verticalField U c) (verticalField U c)

private lemma verticalPair_agree (U : Rect) (c : ℝ) :
    BoundaryAgree U (verticalField U c) (verticalField U c) := by
  intro x _
  rfl

private lemma verticalPair_copy (U : Rect) (c : ℝ) (s : Bool) (x : Vertex U) :
    verticalPair U c (copyVertex U s x) = verticalField U c x := by
  cases s with
  | false => rfl
  | true => exact pairToJoined_copy_true U (verticalPair_agree U c) x

private lemma verticalPair_pos (U : Rect) {c : ℝ} (hc : 0 < c) :
    ∀ z, 0 < verticalPair U c z := by
  intro z
  cases z <;> simp only [verticalPair, pairToJoined, verticalField] <;>
    positivity

private def verticalSource (U : Rect) (c : ℝ) (z : Bool × Edge U) : ℝ :=
  verticalPair U c (copyVertex U z.1 (rightEndpoint U z.2)) -
    verticalPair U c (copyVertex U z.1 (leftEndpoint U z.2))

private lemma verticalSource_bound (U : Rect) (c : ℝ) (z : Bool × Edge U) :
    |verticalSource U c z| ≤ 1 := by
  rcases z with ⟨s, e⟩
  unfold verticalSource
  rw [verticalPair_copy, verticalPair_copy]
  cases e <;> simp [rightEndpoint, leftEndpoint, verticalField, Fin.val_succ]

private lemma verticalSource_hq :
    -∑ x, joinedWeight rect22 x * phiDeriv (0 + 1) 1
          (verticalPair rect22 30 x) *
        generatorIncrement (joinedGenerator rect22) (verticalPair rect22 30) x =
      bondDerivativeSource rect22 (0 + 1) 1 (verticalPair rect22 30)
        (verticalSource rect22 30) := by
  unfold verticalSource
  exact joinedGenerator_source_one_of_positive rect22 1 (verticalPair rect22 30)
    (verticalPair_pos rect22 (c := 30) (by norm_num))

private lemma verticalPair_nonconstant :
    verticalPair rect22 30 (Sum.inl (0, 0)) ≠
      verticalPair rect22 30 (Sum.inl (0, 1)) := by
  simp [verticalPair, pairToJoined, verticalField, rect22]

private lemma verticalPair_shiftMoment_two :
    joinedLeftRowShiftMoment rect22 2 1 (verticalPair rect22 30) = 2049 := by
  unfold joinedLeftRowShiftMoment
  change (∑ j : Fin 3, coordWeight 2 j *
    shift 1 (verticalPair rect22 30 (Sum.inl (0, j))) ^ 2) = 2049
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  norm_num [verticalPair, verticalField, pairToJoined, shift,
    coordWeight, rect22, Fin.val_zero, Fin.val_succ]

private lemma verticalPair_shiftMoment_one :
    joinedLeftRowShiftMoment rect22 1 1 (verticalPair rect22 30) = 64 := by
  unfold joinedLeftRowShiftMoment
  change (∑ j : Fin 3, coordWeight 2 j *
    shift 1 (verticalPair rect22 30 (Sum.inl (0, j))) ^ 1) = 64
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  norm_num [verticalPair, verticalField, pairToJoined, shift,
    coordWeight, rect22, Fin.val_zero, Fin.val_succ]

private lemma verticalPair_defectRowMoment :
    joinedLeftRowMoment rect22
      (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x)) = 1923 := by
  rw [joinedLeftRowMoment_shiftPowerDefect]
  norm_num [verticalPair_shiftMoment_two, verticalPair_shiftMoment_one, rect22]

private lemma verticalPair_normalizedShiftTwo :
    joinedNormalizedLeftRowShiftMoment rect22 (2 * (0 + 1)) 1
      (verticalPair rect22 30) = 2049 / 2 := by
  unfold joinedNormalizedLeftRowShiftMoment
  norm_num only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [verticalPair_shiftMoment_two]
  norm_num [rect22]

private lemma verticalPair_normalizedShiftOne :
    joinedNormalizedLeftRowShiftMoment rect22 (0 + 1) 1
      (verticalPair rect22 30) = 32 := by
  unfold joinedNormalizedLeftRowShiftMoment
  norm_num only [Nat.zero_add]
  rw [verticalPair_shiftMoment_one]
  norm_num [rect22]

private lemma verticalPair_normalizedDefect :
    joinedNormalizedLeftRowMoment rect22
      (fun x => shiftPowerDefect (0 + 1) 1 (verticalPair rect22 30 x)) =
        1923 / 2 := by
  unfold joinedNormalizedLeftRowMoment
  norm_num only [Nat.zero_add]
  rw [verticalPair_defectRowMoment]
  norm_num [rect22]


private lemma verticalPair_baseGap :
    (4 * area rect22 * joinedNormalizedLeftRowShiftMoment rect22
          (2 * 1) 1 (verticalPair rect22 30) -
        4 * area rect22 * (1 : ℝ) ^ (2 * 1)) -
      4 * area rect22 * joinedNormalizedLeftRowMoment rect22
        (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x)) = 992 := by
  have h2 := verticalPair_normalizedShiftTwo
  have hD := verticalPair_normalizedDefect
  norm_num only [Nat.zero_add, Nat.mul_one] at h2
  norm_num only [Nat.zero_add, Nat.mul_one] at hD
  rw [h2, hD]
  norm_num [rect22, area]

/-- Every nonnegative common translation of the nonconstant `rect22` pair
increases its exact residual-majorant gap by `32` per unit translation. -/
theorem rect22_commonTranslation_residualMajorantGap
    {c : ℝ} (hc : 0 ≤ c) :
    (4 * area rect22 * joinedNormalizedLeftRowShiftMoment rect22
          (2 * 1) 1 (fun x => verticalPair rect22 30 x + c) -
        4 * area rect22 * (1 : ℝ) ^ (2 * 1)) -
      4 * area rect22 * joinedNormalizedLeftRowMoment rect22
        (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x + c)) =
      992 + 32 * c := by
  have h := joinedResidualMajorantGap_one_add_const rect22 1
    (verticalPair rect22 30) (verticalPair_pos rect22 (by norm_num)) hc
  rw [verticalPair_baseGap] at h
  norm_num [rect22, area] at h ⊢
  exact h

/-- On `rect22`, arbitrarily large residual-majorant gaps occur for
nonconstant positive fields having the same exponent-one joined-gradient
source and the same uniform bound `|B|≤1`. -/
theorem rect22_sameSource_residualMajorantGap_unbounded (C : ℝ) :
    ∃ c > 0,
      (verticalPair rect22 30 (Sum.inl (0, 0)) + c ≠
        verticalPair rect22 30 (Sum.inl (0, 1)) + c) ∧
      (∀ z, 0 < verticalPair rect22 30 z + c) ∧
      (∀ z, |verticalSource rect22 30 z| ≤ 1) ∧
      (-∑ x, joinedWeight rect22 x * phiDeriv 1 1
            (verticalPair rect22 30 x + c) *
          generatorIncrement (joinedGenerator rect22)
            (fun y => verticalPair rect22 30 y + c) x =
        bondDerivativeSource rect22 1 1
          (fun x => verticalPair rect22 30 x + c) (verticalSource rect22 30)) ∧
      C < (4 * area rect22 * joinedNormalizedLeftRowShiftMoment rect22
          (2 * 1) 1 (fun x => verticalPair rect22 30 x + c) -
        4 * area rect22 * (1 : ℝ) ^ (2 * 1)) -
      4 * area rect22 * joinedNormalizedLeftRowMoment rect22
        (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x + c)) := by
  obtain ⟨c, hc, hpos, hB, hsource, hlarge⟩ :=
    exists_add_const_sameSource_residualMajorantGap_gt rect22
      (b := 1) (β := 1) (by norm_num) (verticalPair rect22 30)
      (verticalPair_pos rect22 (by norm_num)) (verticalSource_bound rect22 30) C
  refine ⟨c, hc, ?_, hpos, verticalSource_bound rect22 30, hsource, hlarge⟩
  intro heq
  exact verticalPair_nonconstant (add_right_cancel heq)

end

end SquareIce.CellGrid.Rect
