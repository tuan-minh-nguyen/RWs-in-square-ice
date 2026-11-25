/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldOptimalResponse

/-! Exact nonzero client for the optimized vertical-corrected fold response. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def optClientBase (x : Vertex rect22) : ℝ :=
  3 + (x.2.val : ℝ)

private def optClientBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def optClientMinus (x : Vertex rect22) : ℝ := optClientBase x

private def optClientPlus (x : Vertex rect22) : ℝ :=
  optClientBase x + optClientBump x

private def optClientSource (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 1 else 0

private lemma optClient_agree :
    BoundaryAgree rect22 optClientMinus optClientPlus := by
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
  · simp [optClientMinus, optClientPlus, optClientBump, hb]

/-- The unrestricted symmetric fold retains a nonzero common boundary datum. -/
theorem rect22_optClient_mean_corner :
    joinedFoldMean rect22 optClientMinus optClientPlus corner22 = 3 := by
  norm_num [joinedFoldMean, optClientMinus, optClientPlus, optClientBase,
    optClientBump, corner22, center22, rect22]

/-- The actual antisymmetric fold is nonzero. -/
theorem rect22_optClient_difference_center :
    joinedFoldDifference rect22 optClientMinus optClientPlus center22 = -2 := by
  norm_num [joinedFoldDifference, optClientMinus, optClientPlus, optClientBase,
    optClientBump, center22, rect22]

/-- Exact normalized response discrepancy. -/
theorem rect22_optClient_responseDifference :
    vertexInner rect22 optClientMinus optClientSource -
      vertexInner rect22 optClientPlus optClientSource = -1 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, coordWeight, optClientMinus,
    optClientPlus, optClientBase, optClientBump, optClientSource,
    area, center22, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact normalized weighted source norm. -/
theorem rect22_optClient_sourceNorm :
    vertexInner rect22 optClientSource optClientSource = 1 / 4 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, coordWeight, optClientSource,
    area, center22, Fin.sum_univ_succ, Fin.sum_univ_two,
    Fintype.sum_prod_type, Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact horizontal energy before any vertical term is added. -/
theorem rect22_optClient_horizontalEnergy :
    joinedFoldHorizontalEnergy rect22 optClientMinus optClientPlus = 2 := by
  simp only [rect22]
  norm_num [joinedFoldHorizontalEnergy, horizontalEnergy, joinedFoldDifference,
    optClientMinus, optClientPlus, optClientBase, optClientBump, gradient_h, gradient_v,
    coordWeight, area, center22, leftEndpoint, rightEndpoint,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The vertical term discarded by the earlier full-energy estimate is exactly
`2`, hence nonempty on this client. -/
theorem rect22_optClient_verticalEnergy :
    joinedFoldVerticalEnergy rect22 optClientMinus optClientPlus = 2 := by
  simp only [rect22]
  norm_num [joinedFoldVerticalEnergy, verticalEnergy, joinedFoldDifference,
    optClientMinus, optClientPlus, optClientBase, optClientBump, gradient_h, gradient_v,
    coordWeight, area, center22, leftEndpoint, rightEndpoint,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The full normalized antisymmetric energy is exactly `4`, not `2`. -/
theorem rect22_optClient_fullEnergy :
    edgeInner rect22
      (gradient rect22 (joinedFoldDifference rect22 optClientMinus optClientPlus))
      (gradient rect22 (joinedFoldDifference rect22 optClientMinus optClientPlus)) = 4 := by
  rw [joinedFold_edgeEnergy_eq_horizontal_add_vertical,
    rect22_optClient_horizontalEnergy, rect22_optClient_verticalEnergy]
  norm_num

lemma rect22_optClient_horizontalEnergy_pos :
    0 < joinedFoldHorizontalEnergy rect22 optClientMinus optClientPlus := by
  rw [rect22_optClient_horizontalEnergy]
  norm_num

lemma rect22_optClient_sourceNorm_pos :
    0 < vertexInner rect22 optClientSource optClientSource := by
  rw [rect22_optClient_sourceNorm]
  norm_num

private lemma sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The new corrected critical parameter is exactly `1 / sqrt 2`, not the
baseline client's illustrative parameter `1 / 2`. -/
theorem rect22_optClient_optimalEpsilon :
    joinedFoldOptimalEpsilon rect22 optClientMinus optClientPlus optClientSource =
      1 / Real.sqrt 2 := by
  unfold joinedFoldOptimalEpsilon
  rw [rect22_optClient_sourceNorm, rect22_optClient_horizontalEnergy, sqrt_quarter]
  norm_num [rect22]

/-- Exact attained corrected absorption minimum. -/
theorem rect22_optClient_optimalDualValue :
    joinedFoldOptimalDualValue rect22 optClientMinus optClientPlus optClientSource =
      2 * Real.sqrt 2 := by
  unfold joinedFoldOptimalDualValue
  rw [rect22_optClient_sourceNorm, rect22_optClient_horizontalEnergy, sqrt_quarter]
  norm_num [rect22]
  ring

/-- Instantiation of the general optimized response theorem. -/
theorem rect22_optClient_optimized_response_bound :
    |vertexInner rect22 optClientMinus optClientSource -
      vertexInner rect22 optClientPlus optClientSource| ≤ 2 * Real.sqrt 2 := by
  rw [← rect22_optClient_optimalDualValue]
  exact abs_joinedFold_responseDifference_le_optimalDualValue
    rect22 optClientMinus optClientPlus optClientSource optClient_agree
      rect22_optClient_horizontalEnergy_pos rect22_optClient_sourceNorm_pos

/-- The same corrected absorption function at the old client's parameter
`ε = 1/2` still has value `3`; optimization lowers it further. -/
theorem rect22_optClient_corrected_at_half :
    (1 / 2 : ℝ) * joinedFoldHorizontalEnergy rect22 optClientMinus optClientPlus +
      (2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
        vertexInner rect22 optClientSource optClientSource = 3 := by
  rw [rect22_optClient_horizontalEnergy, rect22_optClient_sourceNorm]
  norm_num

/-- The uncorrected Wave 90 client's two-term right side at `ε = 1/2` is `4`. -/
theorem rect22_optClient_uncorrected_at_half :
    (1 / 2 : ℝ) * edgeInner rect22
        (gradient rect22 (joinedFoldDifference rect22 optClientMinus optClientPlus))
        (gradient rect22 (joinedFoldDifference rect22 optClientMinus optClientPlus)) +
      (2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
        vertexInner rect22 optClientSource optClientSource = 4 := by
  rw [rect22_optClient_fullEnergy, rect22_optClient_sourceNorm]
  norm_num

/-- Optimization is strictly better than using the corrected bound at the
previously displayed parameter. -/
theorem rect22_optClient_optimal_lt_corrected_at_half :
    joinedFoldOptimalDualValue rect22 optClientMinus optClientPlus optClientSource < 3 := by
  rw [rect22_optClient_optimalDualValue]
  have hnonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The final corrected and optimized value is also strictly below the old
full-energy client's displayed right side. -/
theorem rect22_optClient_optimal_lt_uncorrected_at_half :
    joinedFoldOptimalDualValue rect22 optClientMinus optClientPlus optClientSource < 4 := by
  have hlt := rect22_optClient_optimal_lt_corrected_at_half
  linarith

end

end SquareIce.CellGrid.Rect
