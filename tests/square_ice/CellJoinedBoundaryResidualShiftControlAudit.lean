import SquareIce.Analysis.CellJoinedBoundaryResidualShiftControl

#check @SquareIce.CellGrid.Rect.joinedNormalizedLeftRowShiftMoment
#check @SquareIce.CellGrid.Rect.b_pow_le_joinedNormalizedLeftRowShiftMoment
#check @SquareIce.CellGrid.Rect.joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect
#check @SquareIce.CellGrid.Rect.joinedNormalizedLeftRowMoment_shiftPowerDefect_add_baseline_le
#check @SquareIce.CellGrid.Rect.joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_shiftedLeftRowControl

#print axioms SquareIce.CellGrid.Rect.joinedNormalizedLeftRowShiftMoment
#print axioms SquareIce.CellGrid.Rect.b_pow_le_joinedNormalizedLeftRowShiftMoment
#print axioms SquareIce.CellGrid.Rect.joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect
#print axioms SquareIce.CellGrid.Rect.joinedNormalizedLeftRowMoment_shiftPowerDefect_add_baseline_le
#print axioms SquareIce.CellGrid.Rect.joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_shiftedLeftRowControl

-- Integrated non-vacuous/example client; mathematical statements are unchanged.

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

/-- The actual nonconstant positive pair satisfies the new controlled
successor estimate with its native joined-gradient source. -/
example :
    joinedShiftPowerMoment rect22 (2 * (0 + 1)) 1 (verticalPair rect22 30) +
        2 * (rect22.m : ℝ) ^ 2 * (((0 + 1 : ℕ) : ℝ)) ^ 2 * (1 : ℝ) ^ 2 *
          orderedDirichletEnergy (joinedConductance rect22)
            (fun x => shift 1 (verticalPair rect22 30 x) ^ 0) ≤
      2 * (1 : ℝ) ^ (0 + 1) *
          joinedShiftPowerMoment rect22 (0 + 1) 1 (verticalPair rect22 30) -
        2 * area rect22 * (1 : ℝ) ^ (2 * (0 + 1)) +
        128 * (rect22.m : ℝ) ^ 2 * (((0 + 1 : ℕ) : ℝ)) ^ 2 * (1 : ℝ) ^ 2 *
          joinedShiftPowerMoment rect22 (2 * 0) 1 (verticalPair rect22 30) +
        4 * area rect22 * joinedNormalizedLeftRowShiftMoment rect22
          (2 * (0 + 1)) 1 (verticalPair rect22 30) -
        4 * area rect22 * (1 : ℝ) ^ (2 * (0 + 1)) := by
  exact joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_shiftedLeftRowControl
    rect22 0 (b := 1) (β := 1) (by norm_num) (verticalPair rect22 30)
      (verticalSource rect22 30) (verticalSource_bound rect22 30) verticalSource_hq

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

private lemma verticalPair_residualGap :
    joinedNormalizedLeftRowShiftMoment rect22 (2 * (0 + 1)) 1
        (verticalPair rect22 30) - (1 : ℝ) ^ (2 * (0 + 1)) -
      joinedNormalizedLeftRowMoment rect22
        (fun x => shiftPowerDefect (0 + 1) 1 (verticalPair rect22 30 x)) = 62 := by
  rw [joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect,
    verticalPair_normalizedShiftOne]
  norm_num

/-- On the nonconstant `rect22` pair, the exact residual gap is strictly
positive and equal to `62`.  The same conjunction checks the native source
hypotheses used by the successor estimate. -/
example :
    (verticalPair rect22 30 (Sum.inl (0, 0)) ≠
      verticalPair rect22 30 (Sum.inl (0, 1))) ∧
    (∀ z, |verticalSource rect22 30 z| ≤ 1) ∧
      (-∑ x, joinedWeight rect22 x * phiDeriv (0 + 1) 1
            (verticalPair rect22 30 x) *
          generatorIncrement (joinedGenerator rect22) (verticalPair rect22 30) x =
        bondDerivativeSource rect22 (0 + 1) 1 (verticalPair rect22 30)
          (verticalSource rect22 30)) ∧
      (joinedNormalizedLeftRowShiftMoment rect22 (2 * (0 + 1)) 1
          (verticalPair rect22 30) - (1 : ℝ) ^ (2 * (0 + 1)) -
        joinedNormalizedLeftRowMoment rect22
          (fun x => shiftPowerDefect (0 + 1) 1 (verticalPair rect22 30 x)) = 62 ∧
        0 < (joinedNormalizedLeftRowShiftMoment rect22 (2 * (0 + 1)) 1
          (verticalPair rect22 30) - (1 : ℝ) ^ (2 * (0 + 1)) -
        joinedNormalizedLeftRowMoment rect22
          (fun x => shiftPowerDefect (0 + 1) 1 (verticalPair rect22 30 x)))) := by
  refine ⟨verticalPair_nonconstant, verticalSource_bound rect22 30,
    verticalSource_hq, ?_, ?_⟩
  · exact verticalPair_residualGap
  · rw [verticalPair_residualGap]
    norm_num

end

end SquareIce.CellGrid.Rect
