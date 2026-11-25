/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldFullSource

/-! Nonzero full-source and boundary-correction client on `rect22`. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def fullSourceBase (x : Vertex rect22) : ℝ :=
  3 + (x.2.val : ℝ)

private def fullSourceBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def fullSourceMinus (x : Vertex rect22) : ℝ := fullSourceBase x

private def fullSourcePlus (x : Vertex rect22) : ℝ :=
  fullSourceBase x + fullSourceBump x

private def horizontalSource (x : Vertex rect22) : ℝ := x.1.val

private lemma fullSource_agree :
    BoundaryAgree rect22 fullSourceMinus fullSourcePlus := by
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
  · simp [fullSourceMinus, fullSourcePlus, fullSourceBump, hb]

/-- The symmetric fold retains a nonzero common boundary datum. -/
theorem rect22_fullSource_mean_corner :
    joinedFoldMean rect22 fullSourceMinus fullSourcePlus corner22 = 3 := by
  norm_num [joinedFoldMean, fullSourceMinus, fullSourcePlus, fullSourceBase,
    fullSourceBump, corner22, center22, rect22]

/-- The antisymmetric fold is nonzero at the actual interior vertex. -/
theorem rect22_fullSource_difference_center :
    joinedFoldDifference rect22 fullSourceMinus fullSourcePlus center22 = -2 := by
  norm_num [joinedFoldDifference, fullSourceMinus, fullSourcePlus,
    fullSourceBump, center22, rect22]

/-- The weighted middle-row mass is nonzero even though both boundary values
of the antisymmetric fold are zero. -/
theorem rect22_fullSource_middleRowMass :
    joinedFoldRowMass rect22 fullSourceMinus fullSourcePlus (1 : Fin 3) = -2 := by
  simp only [rect22]
  norm_num [joinedFoldRowMass, joinedFoldDifference, fullSourceMinus,
    fullSourcePlus, fullSourceBase, fullSourceBump, coordWeight,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact omitted right-boundary correction; its doubled value is minus two. -/
theorem rect22_fullSource_rightBoundaryDual :
    joinedFoldRightBoundaryDual rect22 fullSourceMinus fullSourcePlus
      horizontalSource = -1 := by
  simp only [rect22]
  norm_num [joinedFoldRightBoundaryDual, joinedFoldRowMass,
    joinedFoldDifference, fullSourceMinus, fullSourcePlus, fullSourceBase,
    fullSourceBump, horizontalSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

private lemma rect22_fullSource_response_direct :
    vertexInner rect22 fullSourceMinus horizontalSource -
      vertexInner rect22 fullSourcePlus horizontalSource = -1 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, fullSourceMinus, fullSourcePlus,
    fullSourceBase, fullSourceBump, horizontalSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact gradient-only half of the full response; its doubled value is one. -/
theorem rect22_fullSource_horizontalDual :
    joinedFoldHorizontalDual rect22 fullSourceMinus fullSourcePlus
      horizontalSource = 1 / 2 := by
  have h := joinedFold_responseDifference_eq_horizontalDual_add_rightBoundary
    rect22 fullSourceMinus fullSourcePlus horizontalSource
  rw [rect22_fullSource_response_direct, rect22_fullSource_rightBoundaryDual] at h
  linarith

/-- The complete response is the sum `1 + (-2) = -1`. -/
theorem rect22_fullSource_responseDifference :
    vertexInner rect22 fullSourceMinus horizontalSource -
      vertexInner rect22 fullSourcePlus horizontalSource = -1 :=
  rect22_fullSource_response_direct

/-- Dropping the right-boundary correction gives `1`, not the actual `-1`. -/
theorem rect22_fullSource_gradientOnly_ne_response :
    2 * joinedFoldHorizontalDual rect22 fullSourceMinus fullSourcePlus
        horizontalSource ≠
      vertexInner rect22 fullSourceMinus horizontalSource -
        vertexInner rect22 fullSourcePlus horizontalSource := by
  rw [rect22_fullSource_horizontalDual, rect22_fullSource_responseDifference]
  norm_num

/-- The right-corrected response is exactly the gradient contribution. -/
theorem rect22_fullSource_rightCorrected_response :
    vertexInner rect22 fullSourceMinus
        (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x) -
      vertexInner rect22 fullSourcePlus
        (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x) = 1 := by
  rw [joinedFold_responseDifference_rightCorrected_eq_horizontalDual,
    rect22_fullSource_horizontalDual]
  norm_num

/-- A concrete horizontal bond has nonzero antisymmetric gradient. -/
private lemma rect22_fullSource_gradient_ne_zero :
    gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus) ≠ 0 := by
  intro hzero
  have he :
      joinedFoldDifference rect22 fullSourceMinus fullSourcePlus
          ((1 : Fin 3), (1 : Fin 3)) -
        joinedFoldDifference rect22 fullSourceMinus fullSourcePlus
          ((0 : Fin 3), (1 : Fin 3)) = 0 := by
    exact congrFun hzero
      (Sum.inl ((0 : Fin 2), (1 : Fin 3)) : Edge rect22)
  norm_num [joinedFoldDifference, fullSourceMinus, fullSourcePlus,
    fullSourceBase, fullSourceBump, center22, rect22] at he

/-- The exact normalized energy is strictly positive on the nonzero client. -/
theorem rect22_fullSource_differenceEnergy_pos :
    0 < edgeInner rect22
      (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus))
      (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus)) := by
  let F := gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus)
  have hnonneg : 0 ≤ edgeInner rect22 F F := edgeInner_self_nonneg rect22 F
  have hne : edgeInner rect22 F F ≠ 0 := by
    intro hzero
    have hall := (edgeInner_self_eq_zero_iff rect22 F).mp hzero
    exact rect22_fullSource_gradient_ne_zero hall
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- Exact normalized second moment of the right-extension-corrected source. -/
theorem rect22_fullSource_rightCorrected_sourceNorm :
    vertexInner rect22
      (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x)
      (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x) = 3 / 2 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, joinedFoldRightSource, horizontalSource,
    coordWeight, area, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The doubled gradient-only side has exact nonzero square one. -/
theorem rect22_fullSource_rightCorrected_squared_lhs :
    (2 * joinedFoldHorizontalDual rect22 fullSourceMinus fullSourcePlus
        horizontalSource) ^ 2 = 1 := by
  rw [rect22_fullSource_horizontalDual]
  norm_num

/-- Every factor of the corrected energy/source side is strictly positive. -/
theorem rect22_fullSource_rightCorrected_squared_rhs_pos :
    0 < 4 * (2 : ℝ) ^ 2 *
      edgeInner rect22
        (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus))
        (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus)) *
      vertexInner rect22
        (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x)
        (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x) := by
  rw [rect22_fullSource_rightCorrected_sourceNorm]
  have hE := rect22_fullSource_differenceEnergy_pos
  positivity

/-- Instantiation with the original boundary-compatibility premise and every
weighted energy/source factor intact. -/
theorem rect22_fullSource_rightCorrected_bound :
    (2 * joinedFoldHorizontalDual rect22 fullSourceMinus fullSourcePlus
        horizontalSource) ^ 2 ≤
      4 * (2 : ℝ) ^ 2 *
        edgeInner rect22
          (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus))
          (gradient rect22 (joinedFoldDifference rect22 fullSourceMinus fullSourcePlus)) *
        vertexInner rect22
          (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x)
          (fun x => horizontalSource x - joinedFoldRightSource rect22 horizontalSource x) := by
  exact joinedFold_rightCorrected_response_sq_le_four_width_sq_energy
    rect22 fullSourceMinus fullSourcePlus horizontalSource fullSource_agree

end

end SquareIce.CellGrid.Rect
