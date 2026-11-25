/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualRowVariance

/-! Exact nonconstant two-copy cell client for the actual residual variance. -/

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

private lemma verticalPair_normalizedShiftTwo :
    joinedNormalizedLeftRowShiftMoment rect22 (2 * 1) 1
      (verticalPair rect22 30) = 2049 / 2 := by
  unfold joinedNormalizedLeftRowShiftMoment
  norm_num only [Nat.mul_one]
  rw [verticalPair_shiftMoment_two]
  norm_num [rect22]

private lemma verticalPair_normalizedShiftOne :
    joinedNormalizedLeftRowShiftMoment rect22 1 1
      (verticalPair rect22 30) = 32 := by
  unfold joinedNormalizedLeftRowShiftMoment
  rw [verticalPair_shiftMoment_one]
  norm_num [rect22]

/-- The nonconstant three-row data have exact weighted variance one half. -/
theorem rect22_verticalPair_leftRowVariance :
    joinedLeftRowVariance rect22 1 (verticalPair rect22 30) = 1 / 2 := by
  rw [joinedLeftRowVariance_eq_shiftMoment_two_sub_mean_sq,
    verticalPair_normalizedShiftTwo, verticalPair_normalizedShiftOne]
  norm_num

private lemma verticalPair_normalizedDefect :
    joinedNormalizedLeftRowMoment rect22
      (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x)) = 1923 / 2 := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance,
    verticalPair_normalizedShiftOne, rect22_verticalPair_leftRowVariance]
  norm_num

/-- The variance remains one half after every nonnegative common translation. -/
theorem rect22_commonTranslation_leftRowVariance {c : ℝ} (hc : 0 ≤ c) :
    joinedLeftRowVariance rect22 1 (fun x => verticalPair rect22 30 x + c) = 1 / 2 := by
  rw [joinedLeftRowVariance_add_const rect22 1 (verticalPair rect22 30)
    (verticalPair_pos rect22 (by norm_num)) hc]
  exact rect22_verticalPair_leftRowVariance

/-- Exact quadratic growth of the actual normalized residual on the
nonconstant two-copy `rect22` source family. -/
theorem rect22_commonTranslation_normalizedActualResidual {c : ℝ} (hc : 0 ≤ c) :
    joinedNormalizedLeftRowMoment rect22
        (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x + c)) =
      (31 + c) ^ 2 + 1 / 2 := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_add_const
      rect22 1 (verticalPair rect22 30) (verticalPair_pos rect22 (by norm_num)) hc,
    verticalPair_normalizedDefect, verticalPair_normalizedShiftOne]
  ring

/-- At unit common translation the full two-adjoint boundary residual is
exactly `8196`; no residual zeroing or baseline cancellation is used. -/
theorem rect22_unitTranslation_leftBoundaryResidual :
    joinedLeftBoundaryMoment rect22
      (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x + 1)) = 8196 := by
  rw [joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment,
    rect22_commonTranslation_normalizedActualResidual (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [rect22, area]

/-- Concrete actual-residual unboundedness with the literal nonconstant
`rect22` joined-gradient source and its uniform bound `|B|≤1`. -/
theorem rect22_sameSource_actualLeftBoundaryResidual_unbounded (C : ℝ) :
    ∃ c > 0, (∀ z, 0 < verticalPair rect22 30 z + c) ∧
      (∀ z, |verticalSource rect22 30 z| ≤ 1) ∧
      (-∑ x, joinedWeight rect22 x * phiDeriv 1 1
            (verticalPair rect22 30 x + c) *
          generatorIncrement (joinedGenerator rect22)
            (fun y => verticalPair rect22 30 y + c) x =
        bondDerivativeSource rect22 1 1
          (fun x => verticalPair rect22 30 x + c) (verticalSource rect22 30)) ∧
      C < joinedLeftBoundaryMoment rect22
        (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x + c)) := by
  obtain ⟨c, hc, hpos, _, hsource, hlarge⟩ :=
    exists_add_const_sameSource_leftBoundaryResidual_gt rect22
      (verticalPair rect22 30) (verticalPair_pos rect22 (by norm_num))
      (fun z => by simpa only [verticalSource] using verticalSource_bound rect22 30 z) C
  refine ⟨c, hc, hpos, verticalSource_bound rect22 30, ?_, hlarge⟩
  convert hsource using 1
  rfl

end

end SquareIce.CellGrid.Rect
