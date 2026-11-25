/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldDualResponse

/-! Nonzero arbitrary-boundary client for the dual Boolean-fold estimate. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def dualClientBase (x : Vertex rect22) : ℝ :=
  3 + (x.2.val : ℝ)

private def dualClientBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def dualClientMinus (x : Vertex rect22) : ℝ := dualClientBase x

private def dualClientPlus (x : Vertex rect22) : ℝ :=
  dualClientBase x + dualClientBump x

private def dualClientSource (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 1 else 0

private lemma dualClient_agree :
    BoundaryAgree rect22 dualClientMinus dualClientPlus := by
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
  · simp [dualClientMinus, dualClientPlus, dualClientBump, hb]

/-- The symmetric fold has a genuinely nonzero common boundary datum. -/
theorem rect22_dualClient_mean_corner :
    joinedFoldMean rect22 dualClientMinus dualClientPlus corner22 = 3 := by
  norm_num [joinedFoldMean, dualClientMinus, dualClientPlus, dualClientBase,
    dualClientBump, corner22, center22, rect22]

/-- The antisymmetric fold and the source are both nonzero at the interior. -/
theorem rect22_dualClient_difference_center :
    joinedFoldDifference rect22 dualClientMinus dualClientPlus center22 = -2 := by
  norm_num [joinedFoldDifference, dualClientMinus, dualClientPlus,
    dualClientBump, center22, rect22]

theorem rect22_dualClient_source_center : dualClientSource center22 = 1 := by
  norm_num [dualClientSource, center22, rect22]

/-- Exact normalized response discrepancy; it is not a zero example. -/
theorem rect22_dualClient_responseDifference :
    vertexInner rect22 dualClientMinus dualClientSource -
      vertexInner rect22 dualClientPlus dualClientSource = -1 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, coordWeight, dualClientMinus,
    dualClientPlus, dualClientBase, dualClientBump, dualClientSource,
    area, rect22, center22, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact normalized weighted source second moment. -/
theorem rect22_dualClient_sourceNorm :
    vertexInner rect22 dualClientSource dualClientSource = 1 / 4 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, coordWeight, dualClientSource,
    area, rect22, center22, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- An explicit horizontal bond has nonzero antisymmetric gradient. -/
theorem rect22_dualClient_gradient_ne_zero :
    gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus) ≠ 0 := by
  intro hzero
  have he :
      joinedFoldDifference rect22 dualClientMinus dualClientPlus
          ((1 : Fin 3), (1 : Fin 3)) -
        joinedFoldDifference rect22 dualClientMinus dualClientPlus
          ((0 : Fin 3), (1 : Fin 3)) = 0 := by
    exact congrFun hzero
      (Sum.inl ((0 : Fin 2), (1 : Fin 3)) : Edge rect22)
  norm_num [joinedFoldDifference, dualClientMinus, dualClientPlus,
    dualClientBase, dualClientBump, center22, rect22] at he

/-- The exact normalized antisymmetric energy is therefore strictly positive. -/
theorem rect22_dualClient_differenceEnergy_pos :
    0 < edgeInner rect22
      (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus))
      (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)) := by
  let F := gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)
  have hnonneg : 0 ≤ edgeInner rect22 F F := edgeInner_self_nonneg rect22 F
  have hne : edgeInner rect22 F F ≠ 0 := by
    intro hzero
    have hall := (edgeInner_self_eq_zero_iff rect22 F).mp hzero
    exact rect22_dualClient_gradient_ne_zero hall
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- The general squared theorem instantiated with all of its original weighted
terms; subsequent numerical theorems do not replace this statement. -/
theorem rect22_dualClient_squared_bound :
    (vertexInner rect22 dualClientMinus dualClientSource -
        vertexInner rect22 dualClientPlus dualClientSource) ^ 2 ≤
      4 * (2 : ℝ) ^ 2 *
        edgeInner rect22
          (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus))
          (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)) *
        vertexInner rect22 dualClientSource dualClientSource := by
  exact joinedFold_responseDifference_sq_le_four_width_sq_energy
    rect22 dualClientMinus dualClientPlus dualClientSource dualClient_agree

/-- The computed response side of the squared estimate is exactly one. -/
theorem rect22_dualClient_squared_lhs :
    (vertexInner rect22 dualClientMinus dualClientSource -
        vertexInner rect22 dualClientPlus dualClientSource) ^ 2 = 1 := by
  rw [rect22_dualClient_responseDifference]
  norm_num

/-- The energy/source side of the same squared estimate is strictly positive. -/
theorem rect22_dualClient_squared_rhs_pos :
    0 < 4 * (2 : ℝ) ^ 2 *
      edgeInner rect22
        (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus))
        (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)) *
      vertexInner rect22 dualClientSource dualClientSource := by
  rw [rect22_dualClient_sourceNorm]
  have hE := rect22_dualClient_differenceEnergy_pos
  positivity

/-- The arbitrary-positive-parameter absorption estimate on the same client. -/
theorem rect22_dualClient_absorption_bound :
    |vertexInner rect22 dualClientMinus dualClientSource -
        vertexInner rect22 dualClientPlus dualClientSource| ≤
      (1 / 2 : ℝ) *
        edgeInner rect22
          (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus))
          (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)) +
        (2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
          vertexInner rect22 dualClientSource dualClientSource := by
  exact abs_joinedFold_responseDifference_le_scaled_energy_add_source
    rect22 dualClientMinus dualClientPlus dualClientSource dualClient_agree
      (by norm_num : (0 : ℝ) < 1 / 2)

/-- The two absorption summands have a strictly positive total on this
nonzero client; none of them was set to zero to validate the estimate. -/
theorem rect22_dualClient_absorption_rhs_pos :
    0 < (1 / 2 : ℝ) *
      edgeInner rect22
        (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus))
        (gradient rect22 (joinedFoldDifference rect22 dualClientMinus dualClientPlus)) +
      (2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
        vertexInner rect22 dualClientSource dualClientSource := by
  rw [rect22_dualClient_sourceNorm]
  have hE := rect22_dualClient_differenceEnergy_pos
  positivity

end

end SquareIce.CellGrid.Rect
