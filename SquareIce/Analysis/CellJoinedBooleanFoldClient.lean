/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFold

/-! Exact nonzero arbitrary-boundary client for Boolean folding. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def foldClientBase (x : Vertex rect22) : ℝ :=
  3 + (x.2.val : ℝ)

/-- A bump supported at the unique interior vertex of `rect22`. -/
private def foldClientBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def foldClientMinus (x : Vertex rect22) : ℝ := foldClientBase x

private def foldClientPlus (x : Vertex rect22) : ℝ :=
  foldClientBase x + foldClientBump x

private lemma foldClient_agree :
    BoundaryAgree rect22 foldClientMinus foldClientPlus := by
  intro x hx
  by_cases hb : x.1.val = 1 ∧ x.2.val = 1
  · have hxc : x = center22 := by
      apply Prod.ext
      · apply Fin.ext
        simpa [center22, rect22] using hb.1
      · apply Fin.ext
        simpa [center22, rect22] using hb.2
    subst x
    exact (not_onBoundary_center22 hx).elim
  · simp [foldClientMinus, foldClientPlus, foldClientBump, hb]

/-- The common boundary datum is genuinely nonzero. -/
theorem rect22_foldClient_mean_corner :
    joinedFoldMean rect22 foldClientMinus foldClientPlus corner22 = 3 := by
  norm_num [joinedFoldMean, foldClientMinus, foldClientPlus, foldClientBase,
    foldClientBump, corner22, center22, rect22]

/-- The two copies differ at the interior, so the antisymmetric part is nonzero. -/
theorem rect22_foldClient_difference_center :
    joinedFoldDifference rect22 foldClientMinus foldClientPlus center22 = -2 := by
  norm_num [joinedFoldDifference, foldClientMinus, foldClientPlus, foldClientBump, center22, rect22]

/-- The symmetric part is also nonzero at the interior. -/
theorem rect22_foldClient_mean_center :
    joinedFoldMean rect22 foldClientMinus foldClientPlus center22 = 6 := by
  norm_num [joinedFoldMean, foldClientMinus, foldClientPlus, foldClientBase,
    foldClientBump, center22, rect22]

/-- Exact ordinary weighted second moment of the first copy. -/
theorem rect22_foldClient_vertexSq_minus :
    FiniteCell.Response.Grid.vertexSq rect22 foldClientMinus = 66 := by
  simp only [rect22]
  norm_num [FiniteCell.Response.Grid.vertexSq, vertexWeight, coordWeight,
    foldClientMinus, foldClientBase, rect22, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact ordinary weighted second moment of the bumped second copy. -/
theorem rect22_foldClient_vertexSq_plus :
    FiniteCell.Response.Grid.vertexSq rect22 foldClientPlus = 114 := by
  simp only [rect22]
  norm_num [FiniteCell.Response.Grid.vertexSq, vertexWeight, coordWeight,
    foldClientPlus, foldClientBase, foldClientBump, rect22, center22,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact symmetric-fold weighted second moment. -/
theorem rect22_foldClient_vertexSq_mean :
    FiniteCell.Response.Grid.vertexSq rect22
      (joinedFoldMean rect22 foldClientMinus foldClientPlus) = 86 := by
  simp only [rect22]
  norm_num [FiniteCell.Response.Grid.vertexSq, vertexWeight, coordWeight,
    joinedFoldMean, foldClientMinus, foldClientPlus, foldClientBase, foldClientBump,
    rect22, center22, Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact antisymmetric weighted second moment; it is nonzero. -/
theorem rect22_foldClient_vertexSq_difference :
    FiniteCell.Response.Grid.vertexSq rect22
      (joinedFoldDifference rect22 foldClientMinus foldClientPlus) = 4 := by
  simp only [rect22]
  norm_num [FiniteCell.Response.Grid.vertexSq, vertexWeight, coordWeight,
    joinedFoldDifference, foldClientMinus, foldClientPlus, foldClientBump,
    rect22, center22, Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The actual joined moment is the exact fold sum `2 * (86 + 4)`. -/
theorem rect22_foldClient_joinedMoment :
    orderedVertexMoment (joinedWeight rect22)
      (pairToJoined rect22 foldClientMinus foldClientPlus) = 180 := by
  rw [orderedVertexMoment_pairToJoined_eq_foldMoment rect22 foldClientMinus
    foldClientPlus foldClient_agree, rect22_foldClient_vertexSq_mean,
    rect22_foldClient_vertexSq_difference]
  norm_num

/-- The joined normalized-L2 value at total mass `2 * area rect22 = 8`. -/
theorem rect22_foldClient_normalizedMoment :
    joinedNormalizedVertexMoment rect22
      (pairToJoined rect22 foldClientMinus foldClientPlus) = 45 / 2 := by
  unfold joinedNormalizedVertexMoment
  rw [rect22_foldClient_joinedMoment]
  norm_num [area, rect22]

/-- The arbitrary-boundary symmetric fold has nonzero normalized norm `43 / 2`. -/
theorem rect22_foldClient_foldNorm :
    vertexInner rect22 (joinedFoldMean rect22 foldClientMinus foldClientPlus)
      (joinedFoldMean rect22 foldClientMinus foldClientPlus) = 43 / 2 := by
  change (area rect22)⁻¹ * FiniteCell.Response.Grid.vertexSq rect22
    (joinedFoldMean rect22 foldClientMinus foldClientPlus) = 43 / 2
  rw [rect22_foldClient_vertexSq_mean]
  norm_num [area, rect22]

/-- The exact client moments and the sharp theorem force nonzero antisymmetric
energy; no zero-field or equal-copy specialization is being used. -/
theorem rect22_foldClient_one_le_differenceEnergy :
    1 ≤ unnormalizedEnergy rect22 (gradient rect22
      (joinedFoldDifference rect22 foldClientMinus foldClientPlus)) := by
  have h :=
    orderedVertexMoment_pairToJoined_le_two_foldMoment_add_two_width_sq_differenceEnergy
      rect22 foldClientMinus foldClientPlus foldClient_agree
  rw [rect22_foldClient_joinedMoment, rect22_foldClient_vertexSq_mean] at h
  norm_num [rect22] at h ⊢
  linarith

/-- Instantiation of the normalized arbitrary-boundary theorem on the same
nonzero client, with its actual joined mass and all energy terms retained. -/
theorem rect22_foldClient_normalized_bound :
    joinedNormalizedVertexMoment rect22
        (pairToJoined rect22 foldClientMinus foldClientPlus) ≤
      vertexInner rect22 (joinedFoldMean rect22 foldClientMinus foldClientPlus)
          (joinedFoldMean rect22 foldClientMinus foldClientPlus) +
        (2 : ℝ) ^ 2 / 2 * joinedNormalizedDirichletEnergy rect22
          (pairToJoined rect22 foldClientMinus foldClientPlus) := by
  exact joinedNormalizedVertexMoment_pairToJoined_le_fold_norm_add_half_width_sq_energy
    rect22 foldClientMinus foldClientPlus foldClient_agree

end

end SquareIce.CellGrid.Rect
