/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldFullSourceVertical

/-! Nonzero both-axis, boundary-correction and degeneracy clients on `rect22`. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def bothAxisBase (x : Vertex rect22) : ℝ :=
  3 + (x.1.val : ℝ) - (x.2.val : ℝ)

private def bothAxisBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def bothAxisMinus (x : Vertex rect22) : ℝ := bothAxisBase x

private def bothAxisPlus (x : Vertex rect22) : ℝ := bothAxisBase x + bothAxisBump x

private def bothAxisLinearSource (x : Vertex rect22) : ℝ :=
  (x.1.val : ℝ) + 2 * (x.2.val : ℝ)

private def bothAxisPointSource (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 1 else 0

private lemma bothAxis_agree :
    BoundaryAgree rect22 bothAxisMinus bothAxisPlus := by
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
  · simp [bothAxisMinus, bothAxisPlus, bothAxisBump, hb]

/-- The arbitrary common boundary/symmetric part is nonconstant and retained. -/
theorem rect22_bothAxis_mean_corner :
    joinedFoldMean rect22 bothAxisMinus bothAxisPlus corner22 = 3 := by
  norm_num [joinedFoldMean, bothAxisMinus, bothAxisPlus, bothAxisBase,
    bothAxisBump, corner22, center22, rect22]

/-- The arbitrary common value at the middle-left boundary is two, distinct
from its value three at the corner. -/
theorem rect22_bothAxis_mean_left :
    joinedFoldMean rect22 bothAxisMinus bothAxisPlus (0, 1) = 2 := by
  norm_num [joinedFoldMean, bothAxisMinus, bothAxisPlus, bothAxisBase,
    bothAxisBump, center22, rect22]

/-- The actual antisymmetric fold is nonzero. -/
theorem rect22_bothAxis_difference_center :
    joinedFoldDifference rect22 bothAxisMinus bothAxisPlus center22 = -2 := by
  norm_num [joinedFoldDifference, bothAxisMinus, bothAxisPlus, bothAxisBase,
    bothAxisBump, center22, rect22]

/-- Both middle row and column masses are nonzero despite zero boundary data. -/
theorem rect22_bothAxis_middleRowMass :
    joinedFoldRowMass rect22 bothAxisMinus bothAxisPlus (1 : Fin 3) = -2 := by
  simp only [rect22]
  norm_num [joinedFoldRowMass, joinedFoldDifference, bothAxisMinus,
    bothAxisPlus, bothAxisBase, bothAxisBump, coordWeight,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The literal weighted middle column mass. -/
theorem rect22_bothAxis_middleColumnMass :
    joinedFoldColumnMass rect22 bothAxisMinus bothAxisPlus (1 : Fin 3) = -2 := by
  simp only [rect22]
  norm_num [joinedFoldColumnMass, joinedFoldDifference, bothAxisMinus,
    bothAxisPlus, bothAxisBase, bothAxisBump, coordWeight,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact response to the anisotropic source `x + 2y`. -/
theorem rect22_bothAxis_linear_response :
    vertexInner rect22 bothAxisMinus bothAxisLinearSource -
      vertexInner rect22 bothAxisPlus bothAxisLinearSource = -3 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, bothAxisMinus, bothAxisPlus,
    bothAxisBase, bothAxisBump, bothAxisLinearSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact horizontal right-boundary term for the same source. -/
theorem rect22_bothAxis_rightBoundaryDual :
    joinedFoldRightBoundaryDual rect22 bothAxisMinus bothAxisPlus
      bothAxisLinearSource = -2 := by
  simp only [rect22]
  norm_num [joinedFoldRightBoundaryDual, joinedFoldRowMass,
    joinedFoldDifference, bothAxisMinus, bothAxisPlus, bothAxisBase,
    bothAxisBump, bothAxisLinearSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact vertical top-boundary term; it differs from the right term. -/
theorem rect22_bothAxis_topBoundaryDual :
    joinedFoldTopBoundaryDual rect22 bothAxisMinus bothAxisPlus
      bothAxisLinearSource = -5 / 2 := by
  simp only [rect22]
  norm_num [joinedFoldTopBoundaryDual, joinedFoldColumnMass,
    joinedFoldDifference, bothAxisMinus, bothAxisPlus, bothAxisBase,
    bothAxisBump, bothAxisLinearSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The horizontal gradient contribution is one half of its corrected response. -/
theorem rect22_bothAxis_horizontalDual :
    joinedFoldHorizontalDual rect22 bothAxisMinus bothAxisPlus
      bothAxisLinearSource = 1 / 2 := by
  have h := joinedFold_responseDifference_eq_horizontalDual_add_rightBoundary
    rect22 bothAxisMinus bothAxisPlus bothAxisLinearSource
  rw [rect22_bothAxis_linear_response, rect22_bothAxis_rightBoundaryDual] at h
  linarith

/-- The vertical gradient contribution differs from the horizontal one. -/
theorem rect22_bothAxis_verticalDual :
    joinedFoldVerticalDual rect22 bothAxisMinus bothAxisPlus
      bothAxisLinearSource = 1 := by
  have h := joinedFold_responseDifference_eq_verticalDual_add_topBoundary
    rect22 bothAxisMinus bothAxisPlus bothAxisLinearSource
  rw [rect22_bothAxis_linear_response, rect22_bothAxis_topBoundaryDual] at h
  linarith

/-- Right correction gives response one, while dropping its boundary term does
not give the original response minus three. -/
theorem rect22_bothAxis_rightCorrected_response :
    vertexInner rect22 bothAxisMinus
        (fun x => bothAxisLinearSource x -
          joinedFoldRightSource rect22 bothAxisLinearSource x) -
      vertexInner rect22 bothAxisPlus
        (fun x => bothAxisLinearSource x -
          joinedFoldRightSource rect22 bothAxisLinearSource x) = 1 := by
  rw [joinedFold_responseDifference_rightCorrected_eq_horizontalDual,
    rect22_bothAxis_horizontalDual]
  norm_num

/-- Top correction gives response two, not the horizontal corrected value. -/
theorem rect22_bothAxis_topCorrected_response :
    vertexInner rect22 bothAxisMinus
        (fun x => bothAxisLinearSource x -
          joinedFoldTopSource rect22 bothAxisLinearSource x) -
      vertexInner rect22 bothAxisPlus
        (fun x => bothAxisLinearSource x -
          joinedFoldTopSource rect22 bothAxisLinearSource x) = 2 := by
  rw [joinedFold_responseDifference_topCorrected_eq_verticalDual,
    rect22_bothAxis_verticalDual]
  norm_num

/-- Exact norm of the top-corrected anisotropic source. -/
theorem rect22_bothAxis_topCorrected_sourceNorm :
    vertexInner rect22
      (fun x => bothAxisLinearSource x -
        joinedFoldTopSource rect22 bothAxisLinearSource x)
      (fun x => bothAxisLinearSource x -
        joinedFoldTopSource rect22 bothAxisLinearSource x) = 6 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, joinedFoldTopSource, bothAxisLinearSource,
    coordWeight, area, Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Direct instantiation of the corrected vertical energy/source comparison.
Its two sides are respectively `4` and `192`, so every factor is nonzero. -/
theorem rect22_bothAxis_topCorrected_vertical_bound :
    (2 * joinedFoldVerticalDual rect22 bothAxisMinus bothAxisPlus
        bothAxisLinearSource) ^ 2 ≤
      4 * (2 : ℝ) ^ 2 * joinedFoldVerticalEnergy rect22 bothAxisMinus bothAxisPlus *
        vertexInner rect22
          (fun x => bothAxisLinearSource x -
            joinedFoldTopSource rect22 bothAxisLinearSource x)
          (fun x => bothAxisLinearSource x -
            joinedFoldTopSource rect22 bothAxisLinearSource x) := by
  exact joinedFold_topCorrected_response_sq_le_four_height_sq_verticalEnergy
    rect22 bothAxisMinus bothAxisPlus bothAxisLinearSource bothAxis_agree

/-- Omitting the top boundary is a genuine nonzero error on full response. -/
theorem rect22_bothAxis_verticalGradientOnly_ne_response :
    2 * joinedFoldVerticalDual rect22 bothAxisMinus bothAxisPlus
        bothAxisLinearSource ≠
      vertexInner rect22 bothAxisMinus bothAxisLinearSource -
        vertexInner rect22 bothAxisPlus bothAxisLinearSource := by
  rw [rect22_bothAxis_verticalDual, rect22_bothAxis_linear_response]
  norm_num

/-- Exact point-source response and norm for the optimized estimates. -/
theorem rect22_bothAxis_point_response :
    vertexInner rect22 bothAxisMinus bothAxisPointSource -
      vertexInner rect22 bothAxisPlus bothAxisPointSource = -1 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, bothAxisMinus, bothAxisPlus,
    bothAxisBase, bothAxisBump, bothAxisPointSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact point-source norm. -/
theorem rect22_bothAxis_point_sourceNorm :
    vertexInner rect22 bothAxisPointSource bothAxisPointSource = 1 / 4 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, bothAxisPointSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact horizontal antisymmetric energy. -/
theorem rect22_bothAxis_horizontalEnergy :
    joinedFoldHorizontalEnergy rect22 bothAxisMinus bothAxisPlus = 2 := by
  simp only [rect22]
  norm_num [joinedFoldHorizontalEnergy, horizontalEnergy, joinedFoldDifference,
    bothAxisMinus, bothAxisPlus, bothAxisBase, bothAxisBump, gradient_h, gradient_v,
    coordWeight, area, center22, leftEndpoint, rightEndpoint,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact vertical antisymmetric energy. -/
theorem rect22_bothAxis_verticalEnergy :
    joinedFoldVerticalEnergy rect22 bothAxisMinus bothAxisPlus = 2 := by
  simp only [rect22]
  norm_num [joinedFoldVerticalEnergy, verticalEnergy, joinedFoldDifference,
    bothAxisMinus, bothAxisPlus, bothAxisBase, bothAxisBump, gradient_h, gradient_v,
    coordWeight, area, center22, leftEndpoint, rightEndpoint,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- The numerical sides of the corrected comparison are `4` and `192`, so the
client is nonzero on every factor. -/
theorem rect22_bothAxis_topCorrected_vertical_sides :
    (2 * joinedFoldVerticalDual rect22 bothAxisMinus bothAxisPlus
        bothAxisLinearSource) ^ 2 = 4 ∧
      4 * (2 : ℝ) ^ 2 * joinedFoldVerticalEnergy rect22 bothAxisMinus bothAxisPlus *
        vertexInner rect22
          (fun x => bothAxisLinearSource x -
            joinedFoldTopSource rect22 bothAxisLinearSource x)
          (fun x => bothAxisLinearSource x -
            joinedFoldTopSource rect22 bothAxisLinearSource x) = 192 := by
  rw [rect22_bothAxis_verticalDual, rect22_bothAxis_verticalEnergy,
    rect22_bothAxis_topCorrected_sourceNorm]
  norm_num

lemma rect22_bothAxis_verticalEnergy_pos :
    0 < joinedFoldVerticalEnergy rect22 bothAxisMinus bothAxisPlus := by
  rw [rect22_bothAxis_verticalEnergy]
  norm_num

lemma rect22_bothAxis_point_sourceNorm_pos :
    0 < vertexInner rect22 bothAxisPointSource bothAxisPointSource := by
  rw [rect22_bothAxis_point_sourceNorm]
  norm_num

private lemma bothAxis_sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Exact vertical critical parameter. -/
theorem rect22_bothAxis_verticalOptimalEpsilon :
    joinedFoldVerticalOptimalEpsilon rect22 bothAxisMinus bothAxisPlus
      bothAxisPointSource = 1 / Real.sqrt 2 := by
  unfold joinedFoldVerticalOptimalEpsilon
  rw [rect22_bothAxis_point_sourceNorm, rect22_bothAxis_verticalEnergy,
    bothAxis_sqrt_quarter]
  norm_num [rect22]

/-- Exact minimized vertical dual value. -/
theorem rect22_bothAxis_verticalOptimalDualValue :
    joinedFoldVerticalOptimalDualValue rect22 bothAxisMinus bothAxisPlus
      bothAxisPointSource = 2 * Real.sqrt 2 := by
  unfold joinedFoldVerticalOptimalDualValue
  rw [rect22_bothAxis_point_sourceNorm, rect22_bothAxis_verticalEnergy,
    bothAxis_sqrt_quarter]
  norm_num [rect22]
  ring

/-- The horizontal and vertical optima coincide on this square, centrally
supported client; no strict axis winner is inferred. -/
theorem rect22_bothAxis_horizontal_eq_vertical_optimum :
    joinedFoldOptimalDualValue rect22 bothAxisMinus bothAxisPlus bothAxisPointSource =
      joinedFoldVerticalOptimalDualValue rect22 bothAxisMinus bothAxisPlus
        bothAxisPointSource := by
  unfold joinedFoldOptimalDualValue joinedFoldVerticalOptimalDualValue
  rw [rect22_bothAxis_horizontalEnergy, rect22_bothAxis_verticalEnergy]
  norm_num [rect22]

/-- The minimum after separate-axis optimization is exactly `2 sqrt 2`. -/
theorem rect22_bothAxis_optimalDualValue :
    joinedFoldBothAxisOptimalDualValue rect22 bothAxisMinus bothAxisPlus
      bothAxisPointSource = 2 * Real.sqrt 2 := by
  unfold joinedFoldBothAxisOptimalDualValue
  rw [rect22_bothAxis_horizontal_eq_vertical_optimum,
    rect22_bothAxis_verticalOptimalDualValue, min_self]

/-- Instantiation of the universal both-axis bound, with no positivity side
conditions needed by the theorem itself. -/
theorem rect22_bothAxis_optimized_response_bound :
    |vertexInner rect22 bothAxisMinus bothAxisPointSource -
      vertexInner rect22 bothAxisPlus bothAxisPointSource| ≤ 2 * Real.sqrt 2 := by
  rw [← rect22_bothAxis_optimalDualValue]
  exact abs_joinedFold_responseDifference_le_bothAxisOptimalDualValue
    rect22 bothAxisMinus bothAxisPlus bothAxisPointSource bothAxis_agree

/-- The vertical absorption function at `1/2` is three, and its unique minimum
strictly improves that displayed parameter. -/
theorem rect22_bothAxis_vertical_at_half :
    (1 / 2 : ℝ) * joinedFoldVerticalEnergy rect22 bothAxisMinus bothAxisPlus +
      (2 : ℝ) ^ 2 / (1 / 2 : ℝ) *
        vertexInner rect22 bothAxisPointSource bothAxisPointSource = 3 := by
  rw [rect22_bothAxis_verticalEnergy, rect22_bothAxis_point_sourceNorm]
  norm_num

/-- Strict comparison of optimized and displayed vertical absorption values. -/
theorem rect22_bothAxis_vertical_optimal_lt_half :
    joinedFoldVerticalOptimalDualValue rect22 bothAxisMinus bothAxisPlus
      bothAxisPointSource < 3 := by
  rw [rect22_bothAxis_verticalOptimalDualValue]
  have hnonneg : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Identical Boolean copies give a zero both-axis value despite the arbitrary
nonconstant common profile and nonzero test source. -/
theorem rect22_bothAxis_equalPairs_optimalValue_zero :
    joinedFoldBothAxisOptimalDualValue rect22 bothAxisBase bothAxisBase
      bothAxisPointSource = 0 := by
  have hdiff : joinedFoldDifference rect22 bothAxisBase bothAxisBase = fun _ => 0 := by
    funext x
    unfold joinedFoldDifference
    ring
  have hH : joinedFoldHorizontalEnergy rect22 bothAxisBase bothAxisBase = 0 := by
    unfold joinedFoldHorizontalEnergy
    rw [hdiff]
    change (area rect22)⁻¹ * horizontalEnergy rect22
      (gradient rect22 (0 : Vertex rect22 → ℝ)) = 0
    rw [map_zero]
    simp [horizontalEnergy]
  have hV : joinedFoldVerticalEnergy rect22 bothAxisBase bothAxisBase = 0 := by
    unfold joinedFoldVerticalEnergy
    rw [hdiff]
    change (area rect22)⁻¹ * verticalEnergy rect22
      (gradient rect22 (0 : Vertex rect22 → ℝ)) = 0
    rw [map_zero]
    simp [verticalEnergy]
  unfold joinedFoldBothAxisOptimalDualValue joinedFoldOptimalDualValue
    joinedFoldVerticalOptimalDualValue
  rw [hH, hV]
  simp

/-- The general vanishing test returns exactly zero response on those copies. -/
theorem rect22_bothAxis_equalPairs_response_zero :
    vertexInner rect22 bothAxisBase bothAxisPointSource -
      vertexInner rect22 bothAxisBase bothAxisPointSource = 0 := by
  exact joinedFold_responseDifference_eq_zero_of_bothAxisOptimalDualValue_eq_zero
    rect22 bothAxisBase bothAxisBase bothAxisPointSource
    (fun _ _ => rfl) rect22_bothAxis_equalPairs_optimalValue_zero

end

end SquareIce.CellGrid.Rect
