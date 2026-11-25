/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualOscillation

/-! Nonconstant and constant clients for the actual residual pair oscillation. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private def oscVerticalField (U : Rect) (c : ℝ) (x : Vertex U) : ℝ :=
  c + (x.2.val : ℝ)

private def oscVerticalPair (U : Rect) (c : ℝ) : JoinedVertex U → ℝ :=
  pairToJoined U (oscVerticalField U c) (oscVerticalField U c)

private lemma oscVerticalPair_agree (U : Rect) (c : ℝ) :
    BoundaryAgree U (oscVerticalField U c) (oscVerticalField U c) := by
  intro x _
  rfl

private lemma oscVerticalPair_copy (U : Rect) (c : ℝ) (s : Bool) (x : Vertex U) :
    oscVerticalPair U c (copyVertex U s x) = oscVerticalField U c x := by
  cases s with
  | false => rfl
  | true => exact pairToJoined_copy_true U (oscVerticalPair_agree U c) x

private lemma oscVerticalPair_pos (U : Rect) {c : ℝ} (hc : 0 < c) :
    ∀ z, 0 < oscVerticalPair U c z := by
  intro z
  cases z <;> simp only [oscVerticalPair, pairToJoined, oscVerticalField] <;>
    positivity

private def oscVerticalSource (U : Rect) (c : ℝ) (z : Bool × Edge U) : ℝ :=
  oscVerticalPair U c (copyVertex U z.1 (rightEndpoint U z.2)) -
    oscVerticalPair U c (copyVertex U z.1 (leftEndpoint U z.2))

private lemma oscVerticalSource_bound (U : Rect) (c : ℝ) (z : Bool × Edge U) :
    |oscVerticalSource U c z| ≤ 1 := by
  rcases z with ⟨s, e⟩
  unfold oscVerticalSource
  rw [oscVerticalPair_copy, oscVerticalPair_copy]
  cases e <;> simp [rightEndpoint, leftEndpoint, oscVerticalField, Fin.val_succ]

/-- The three nonconstant shifted rows `31,32,33` have ordered weighted pair
oscillation exactly four.  Endpoint coordinate weights are one half. -/
theorem rect22_oscVerticalPair_rowOscillation :
    joinedLeftRowOscillation rect22 1 (oscVerticalPair rect22 30) = 4 := by
  unfold joinedLeftRowOscillation
  change (∑ j : Fin 3, ∑ k : Fin 3, coordWeight 2 j * coordWeight 2 k *
    (shift 1 (oscVerticalPair rect22 30 (Sum.inl (0, j))) -
      shift 1 (oscVerticalPair rect22 30 (Sum.inl (0, k)))) ^ 2) = 4
  norm_num [Fin.sum_univ_succ, oscVerticalPair, oscVerticalField,
    pairToJoined, shift, coordWeight, rect22, Fin.val_zero, Fin.val_succ]

/-- Unequal first and last rows force positive actual normalized residual. -/
theorem rect22_oscVerticalPair_normalizedResidual_pos :
    0 < joinedNormalizedLeftRowMoment rect22
      (fun x => shiftPowerDefect 1 1 (oscVerticalPair rect22 30 x)) := by
  apply joinedNormalizedLeftRowMoment_shiftPowerDefect_one_pos_of_shift_ne
    rect22 1 (oscVerticalPair rect22 30) 0 2
  norm_num [oscVerticalPair, oscVerticalField, pairToJoined, shift, rect22,
    Fin.val_zero, Fin.val_succ]

/-- The explicit outer-row pair lower bound is nonzero: its left side is `1`
and the exact right side is twice the actual residual. -/
theorem rect22_oscVerticalPair_outerPair_le_actualResidual :
    (1 : ℝ) ≤ 8 * joinedNormalizedLeftRowMoment rect22
      (fun x => shiftPowerDefect 1 1 (oscVerticalPair rect22 30 x)) := by
  have h := coordWeight_pair_shift_sub_sq_le_two_n_sq_mul_normalizedDefect_one
    rect22 1 (oscVerticalPair rect22 30) 0 2
  norm_num [oscVerticalPair, oscVerticalField, pairToJoined, shift, coordWeight,
    rect22, Fin.val_zero, Fin.val_succ] at h ⊢
  exact h

/-- Constant zero fields attain the sharp zero-residual criterion. -/
theorem rect22_zeroField_normalizedResidual_eq_zero :
    joinedNormalizedLeftRowMoment rect22
      (fun x => shiftPowerDefect 1 1 ((0 : JoinedVertex rect22 → ℝ) x)) = 0 := by
  apply (joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_zero_iff
    rect22 1 (0 : JoinedVertex rect22 → ℝ)).mpr
  intro j
  norm_num [shift]

/-- Literal positive nonconstant `rect22` joined-gradient source for the new
mean-excess/oscillation recurrence. -/
theorem rect22_oscVerticalPair_joinedGenerator_source :
    -∑ x, joinedWeight rect22 x * phiDeriv 1 1 (oscVerticalPair rect22 30 x) *
        generatorIncrement (joinedGenerator rect22) (oscVerticalPair rect22 30) x =
      bondDerivativeSource rect22 1 1 (oscVerticalPair rect22 30)
        (oscVerticalSource rect22 30) := by
  have h := joinedGenerator_source_one_of_positive rect22 1
    (oscVerticalPair rect22 30) (oscVerticalPair_pos rect22 (by norm_num))
  exact h

/-- Full native exponent-one recurrence on the nonconstant `rect22` source.
The predecessor energy and zero-order moment, both baselines, coefficient
`128`, squared mean excess, and exact ordered pair oscillation are retained. -/
theorem rect22_oscVerticalPair_meanExcess_oscillation_recurrence :
    joinedShiftPowerMoment rect22 2 1 (oscVerticalPair rect22 30) +
        2 * (rect22.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
          orderedDirichletEnergy (joinedConductance rect22)
            (fun x => shift 1 (oscVerticalPair rect22 30 x) ^ 0) ≤
      2 * 1 * joinedShiftPowerMoment rect22 1 1 (oscVerticalPair rect22 30) -
        2 * area rect22 * (1 : ℝ) ^ 2 +
        128 * (rect22.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 *
          joinedShiftPowerMoment rect22 0 1 (oscVerticalPair rect22 30) +
        4 * area rect22 *
          ((joinedNormalizedLeftRowShiftMoment rect22 1 1
              (oscVerticalPair rect22 30) - 1) ^ 2 +
            (2 * (rect22.n : ℝ) ^ 2)⁻¹ *
              joinedLeftRowOscillation rect22 1 (oscVerticalPair rect22 30)) := by
  exact joinedShiftPowerMoment_two_add_predecessorEnergy_le_vertexMoment_add_meanExcess_sq_add_oscillation
    rect22 (by norm_num) (oscVerticalPair rect22 30) (oscVerticalSource rect22 30)
      (oscVerticalSource_bound rect22 30) rect22_oscVerticalPair_joinedGenerator_source

end

end SquareIce.CellGrid.Rect
