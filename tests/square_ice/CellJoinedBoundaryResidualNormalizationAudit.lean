import SquareIce.Analysis.CellJoinedBoundaryResidualNormalization

#check @SquareIce.CellGrid.Rect.joinedLeftRowMoment
#check @SquareIce.CellGrid.Rect.joinedNormalizedLeftRowMoment
#check @SquareIce.CellGrid.Rect.joinedLeftRowShiftMoment
#check @SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment
#check @SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment
#check @SquareIce.CellGrid.Rect.joinedLeftRowMoment_shiftPowerDefect
#check @SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_shiftPowerDefect
#check @SquareIce.CellGrid.Rect.joinedGenerator_source_one_of_positive
#check @SquareIce.CellGrid.Rect.joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual

#print axioms SquareIce.CellGrid.Rect.joinedLeftRowMoment
#print axioms SquareIce.CellGrid.Rect.joinedNormalizedLeftRowMoment
#print axioms SquareIce.CellGrid.Rect.joinedLeftRowShiftMoment
#print axioms SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment
#print axioms SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment
#print axioms SquareIce.CellGrid.Rect.joinedLeftRowMoment_shiftPowerDefect
#print axioms SquareIce.CellGrid.Rect.joinedLeftBoundaryMoment_shiftPowerDefect
#print axioms SquareIce.CellGrid.Rect.joinedGenerator_source_one_of_positive
#print axioms SquareIce.CellGrid.Rect.joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual

-- Integrated non-vacuous/client examples; mathematical statements are unchanged.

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

/-- The nonconstant offset vertical pair has a native gradient source and
satisfies the normalized successor recurrence. -/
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
        4 * area rect22 * joinedNormalizedLeftRowMoment rect22
          (fun x => shiftPowerDefect (0 + 1) 1 (verticalPair rect22 30 x)) := by
  exact joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual
    rect22 0 (b := 1) (β := 1) (by norm_num) (verticalPair rect22 30)
      (verticalSource rect22 30) (verticalSource_bound rect22 30) verticalSource_hq

private lemma verticalPair_nonconstant :
    verticalPair rect22 30 (Sum.inl (0, 0)) ≠
      verticalPair rect22 30 (Sum.inl (0, 1)) := by
  simp [verticalPair, pairToJoined, verticalField, rect22]

private lemma verticalPair_anchor :
    joinedLeftAnchor rect22 (verticalPair rect22 30) = verticalPair rect22 30 := by
  funext z
  cases z <;> rfl

private lemma verticalPair_defect :
    (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x)) =
      verticalPair rect22 30 := by
  funext z
  simp [shiftPowerDefect,
    shift_of_nonneg (verticalPair_pos rect22 (c := 30) (by norm_num) z).le]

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

private lemma verticalPair_shifted_anchor :
    joinedLeftAnchor rect22 (fun x => shift 1 (verticalPair rect22 30 x) ^ 1) =
      (fun x => shift 1 (verticalPair rect22 30 x) ^ 1) := by
  funext z
  cases z <;> rfl

private lemma verticalPair_defectMoment :
    orderedVertexMoment (joinedWeight rect22)
      (fun x => shiftPowerDefect 1 1 (verticalPair rect22 30 x)) = 7692 := by
  rw [verticalPair_defect, ← verticalPair_anchor]
  change joinedLeftBoundaryMoment rect22 (verticalPair rect22 30) = 7692
  rw [joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment]
  have hrow : joinedLeftRowMoment rect22 (verticalPair rect22 30) = 1923 := by
    simpa only [verticalPair_defect] using verticalPair_defectRowMoment
  rw [hrow]
  norm_num [rect22]

private lemma verticalPair_secondMoment :
    joinedShiftPowerMoment rect22 (2 * (0 + 1)) 1 (verticalPair rect22 30) = 8196 := by
  have hordered : orderedVertexMoment (joinedWeight rect22)
      (fun x => shift 1 (verticalPair rect22 30 x) ^ 1) = 8196 := by
    rw [← verticalPair_shifted_anchor]
    change joinedLeftBoundaryMoment rect22
      (fun x => shift 1 (verticalPair rect22 30 x) ^ 1) = 8196
    rw [joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment]
    have hrow : joinedLeftRowMoment rect22
        (fun x => shift 1 (verticalPair rect22 30 x) ^ 1) = 2049 := by
      simpa [joinedLeftRowMoment, joinedLeftRowShiftMoment] using
        verticalPair_shiftMoment_two
    rw [hrow]
    norm_num [rect22]
  simpa [joinedShiftPowerMoment, orderedVertexMoment] using hordered

private lemma verticalPair_firstMoment :
    joinedShiftPowerMoment rect22 (0 + 1) 1 (verticalPair rect22 30) = 256 := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_eq
    rect22 1 1 (verticalPair rect22 30)
  rw [verticalPair_defectMoment] at h
  have hsecond : joinedShiftPowerMoment rect22 (2 * 1) 1
      (verticalPair rect22 30) = 8196 := by
    simpa using verticalPair_secondMoment
  rw [hsecond] at h
  change joinedShiftPowerMoment rect22 1 1 (verticalPair rect22 30) = 256
  norm_num [rect22, area] at h
  linarith

private lemma verticalPair_zeroMoment :
    joinedShiftPowerMoment rect22 (2 * 0) 1 (verticalPair rect22 30) = 8 := by
  simpa [joinedShiftPowerMoment] using total_joinedWeight22

private lemma verticalPair_predecessorEnergy :
    orderedDirichletEnergy (joinedConductance rect22)
      (fun x => shift 1 (verticalPair rect22 30 x) ^ 0) = 0 := by
  simp [orderedDirichletEnergy]

/-- Complete nonconstant obstruction to deleting the residual.  All native
source hypotheses hold for the offset vertical pair, yet the residual-free
successor inequality would read `8196 ≤ 4600`. -/
example :
    (verticalPair rect22 30 (Sum.inl (0, 0)) ≠
      verticalPair rect22 30 (Sum.inl (0, 1))) ∧
    (∀ z, |verticalSource rect22 30 z| ≤ 1) ∧
      (-∑ x, joinedWeight rect22 x * phiDeriv (0 + 1) 1
            (verticalPair rect22 30 x) *
          generatorIncrement (joinedGenerator rect22) (verticalPair rect22 30) x =
        bondDerivativeSource rect22 (0 + 1) 1 (verticalPair rect22 30)
          (verticalSource rect22 30)) ∧
      ¬ (joinedShiftPowerMoment rect22 (2 * (0 + 1)) 1 (verticalPair rect22 30) +
          2 * (rect22.m : ℝ) ^ 2 * (((0 + 1 : ℕ) : ℝ)) ^ 2 * (1 : ℝ) ^ 2 *
            orderedDirichletEnergy (joinedConductance rect22)
              (fun x => shift 1 (verticalPair rect22 30 x) ^ 0) ≤
        2 * (1 : ℝ) ^ (0 + 1) *
            joinedShiftPowerMoment rect22 (0 + 1) 1 (verticalPair rect22 30) -
          2 * area rect22 * (1 : ℝ) ^ (2 * (0 + 1)) +
          128 * (rect22.m : ℝ) ^ 2 * (((0 + 1 : ℕ) : ℝ)) ^ 2 * (1 : ℝ) ^ 2 *
            joinedShiftPowerMoment rect22 (2 * 0) 1 (verticalPair rect22 30)) := by
  refine ⟨verticalPair_nonconstant, verticalSource_bound rect22 30,
    verticalSource_hq, ?_⟩
  intro h
  rw [verticalPair_secondMoment, verticalPair_firstMoment, verticalPair_zeroMoment,
    verticalPair_predecessorEnergy] at h
  norm_num [rect22, area] at h

end

end SquareIce.CellGrid.Rect
