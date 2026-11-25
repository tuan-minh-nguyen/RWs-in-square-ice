/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBooleanFoldJointResponse

/-! Exact joint absorbing-field minimization on a nonzero `rect22` client. -/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators

noncomputable section

private def jointClientBase (x : Vertex rect22) : ℝ :=
  3 + (x.2.val : ℝ)

private def jointClientBump (x : Vertex rect22) : ℝ :=
  if x.1.val = 1 ∧ x.2.val = 1 then 4 else 0

private def jointClientMinus (x : Vertex rect22) : ℝ := jointClientBase x

private def jointClientPlus (x : Vertex rect22) : ℝ :=
  jointClientBase x + jointClientBump x

private def jointClientSource (x : Vertex rect22) : ℝ := x.1.val

/-- The candidate optimal row heights. The two rows with zero antisymmetric
mass are centred; the charged row is shifted slightly to the right. -/
private def jointClientOptimalA : Fin 3 → ℝ :=
  ![1, 1 + 1 / Real.sqrt 15, 1]

private lemma jointClient_agree :
    BoundaryAgree rect22 jointClientMinus jointClientPlus := by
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
  · simp [jointClientMinus, jointClientPlus, jointClientBump, hb]

/-- The common boundary datum and antisymmetric fold are both nonzero. -/
theorem rect22_jointClient_mean_corner :
    joinedFoldMean rect22 jointClientMinus jointClientPlus corner22 = 3 := by
  norm_num [joinedFoldMean, jointClientMinus, jointClientPlus, jointClientBase,
    jointClientBump, corner22, center22, rect22]

theorem rect22_jointClient_difference_center :
    joinedFoldDifference rect22 jointClientMinus jointClientPlus center22 = -2 := by
  norm_num [joinedFoldDifference, jointClientMinus, jointClientPlus,
    jointClientBase, jointClientBump, center22, rect22]

/-- The horizontal Dirichlet component retained by the response estimate. -/
theorem rect22_jointClient_horizontalEnergy :
    joinedFoldHorizontalEnergy rect22 jointClientMinus jointClientPlus = 2 := by
  simp only [rect22]
  norm_num [joinedFoldHorizontalEnergy, horizontalEnergy, joinedFoldDifference,
    jointClientMinus, jointClientPlus, jointClientBase, jointClientBump,
    gradient_h, coordWeight, area, center22, leftEndpoint, rightEndpoint,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]

/-- Exact absorbed source norm for an arbitrary three-row absorbing field. -/
theorem rect22_jointClient_absorbedSourceNorm (a : Fin 3 → ℝ) :
    vertexInner rect22 (joinedFoldAbsorbedSource rect22 jointClientSource a)
      (joinedFoldAbsorbedSource rect22 jointClientSource a) =
    1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4 := by
  simp only [rect22]
  norm_num [vertexInner, vertexWeight, joinedFoldAbsorbedSource,
    joinedFoldHorizontalLift, jointClientSource, coordWeight, area,
    Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]
  ring

/-- Exact remaining right-boundary defect. Only the charged middle row occurs. -/
theorem rect22_jointClient_boundaryDefect (a : Fin 3 → ℝ) :
    joinedFoldBoundaryDefect rect22 jointClientMinus jointClientPlus
      jointClientSource a = (a 1 - 2) / 2 := by
  simp only [rect22]
  norm_num [joinedFoldBoundaryDefect, joinedFoldRightBoundaryDual,
    joinedFoldRowMass, joinedFoldDifference, joinedFoldAbsorbedSource,
    joinedFoldHorizontalLift, jointClientMinus, jointClientPlus,
    jointClientBase, jointClientBump, jointClientSource, coordWeight, area,
    center22, Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
    Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]
  ring

/-- The completely expanded joint value for an arbitrary absorbing field. -/
theorem rect22_jointClient_jointDualValue (a : Fin 3 → ℝ) :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
      jointClientSource a =
    4 * Real.sqrt 2 * Real.sqrt
        (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4) +
      |a 1 - 2| := by
  unfold joinedFoldJointDualValue
  rw [rect22_jointClient_absorbedSourceNorm, rect22_jointClient_boundaryDefect,
    rect22_jointClient_horizontalEnergy]
  norm_num [rect22, abs_div]
  ring

private lemma sqrt15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt15_ne_zero : Real.sqrt 15 ≠ 0 := sqrt15_pos.ne'
private lemma sqrt15_sq : (Real.sqrt 15 : ℝ) ^ 2 = 15 :=
  Real.sq_sqrt (by norm_num)

private lemma one_lt_sqrt15 : 1 < Real.sqrt 15 := by
  have h := Real.sqrt_lt_sqrt (show 0 ≤ (1 : ℝ) by norm_num)
    (show (1 : ℝ) < 15 by norm_num)
  simpa using h

/-- At the displayed optimal field the absorbed source norm is `8/15`. -/
theorem rect22_jointClient_optimal_sourceNorm :
    vertexInner rect22
      (joinedFoldAbsorbedSource rect22 jointClientSource jointClientOptimalA)
      (joinedFoldAbsorbedSource rect22 jointClientSource jointClientOptimalA) =
      8 / 15 := by
  rw [rect22_jointClient_absorbedSourceNorm]
  simp only [jointClientOptimalA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hr : (1 / Real.sqrt 15 : ℝ) ^ 2 = 1 / 15 := by
    rw [div_pow, one_pow, sqrt15_sq]
  rw [show (1 + 1 / Real.sqrt 15 - 1 : ℝ) = 1 / Real.sqrt 15 by ring, hr]
  norm_num

/-- Its boundary defect is nonzero and points left. -/
theorem rect22_jointClient_optimal_boundaryDefect :
    joinedFoldBoundaryDefect rect22 jointClientMinus jointClientPlus
      jointClientSource jointClientOptimalA =
      (1 / Real.sqrt 15 - 1) / 2 := by
  rw [rect22_jointClient_boundaryDefect]
  simp only [jointClientOptimalA, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sqrt_two_mul_optimal_sourceNorm :
    Real.sqrt 2 * Real.sqrt (8 / 15 : ℝ) = 4 / Real.sqrt 15 := by
  rw [← Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
  have hcalc : (2 * (8 / 15) : ℝ) = (4 / Real.sqrt 15) ^ 2 := by
    rw [div_pow, sqrt15_sq]
    norm_num
  rw [hcalc, Real.sqrt_sq]
  positivity

private lemma one_div_sqrt15_lt_one : 1 / Real.sqrt 15 < 1 :=
  (div_lt_one sqrt15_pos).mpr one_lt_sqrt15

/-- The joint value at the candidate optimum is exactly `1 + sqrt 15`. -/
theorem rect22_jointClient_optimal_jointDualValue :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
      jointClientSource jointClientOptimalA = 1 + Real.sqrt 15 := by
  unfold joinedFoldJointDualValue
  rw [rect22_jointClient_horizontalEnergy, rect22_jointClient_optimal_sourceNorm,
    rect22_jointClient_optimal_boundaryDefect]
  norm_num [rect22]
  rw [← Real.sqrt_div (show 0 ≤ (8 : ℝ) by norm_num)]
  simp only [← one_div]
  have habs : |(1 / Real.sqrt 15 - 1 : ℝ) / 2| =
      (1 - 1 / Real.sqrt 15) / 2 := by
    rw [abs_of_nonpos]
    · ring
    · have hlt := one_div_sqrt15_lt_one
      linarith
  rw [habs, mul_assoc, sqrt_two_mul_optimal_sourceNorm]
  have hr : 15 / Real.sqrt 15 = Real.sqrt 15 := by
    apply (div_eq_iff sqrt15_ne_zero).mpr
    nlinarith [sqrt15_sq]
  calc
    4 * (4 / Real.sqrt 15) + 2 * ((1 - 1 / Real.sqrt 15) / 2) =
        1 + 15 / Real.sqrt 15 := by ring
    _ = 1 + Real.sqrt 15 := by rw [hr]

private lemma sqrt15_tangent (u : ℝ) :
    Real.sqrt 15 + u ≤ 4 * Real.sqrt (1 + u ^ 2) := by
  have hq : 0 ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_nonneg _
  by_cases hnonneg : 0 ≤ Real.sqrt 15 + u
  · apply (sq_le_sq₀ hnonneg (mul_nonneg (by norm_num) hq)).mp
    have hs := Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)
    nlinarith [sq_nonneg (Real.sqrt 15 * u - 1), sqrt15_sq]
  · have hle : Real.sqrt 15 + u ≤ 0 := by linarith
    exact hle.trans (mul_nonneg (by norm_num) hq)

private lemma jointClient_energyTerm_le (a : Fin 3 → ℝ) :
    4 * Real.sqrt (1 + (a 1 - 1) ^ 2) ≤
      4 * Real.sqrt 2 * Real.sqrt
        (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4) := by
  have hsqrt : Real.sqrt (1 + (a 1 - 1) ^ 2) ≤
      Real.sqrt 2 * Real.sqrt
        (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4) := by
    rw [← Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (a 0 - 1), sq_nonneg (a 2 - 1)]
  calc
    4 * Real.sqrt (1 + (a 1 - 1) ^ 2) ≤
        4 * (Real.sqrt 2 * Real.sqrt
          (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4)) :=
      mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    _ = _ := by ring

private lemma jointClient_optimal_lower (a : Fin 3 → ℝ) :
    1 + Real.sqrt 15 ≤
      4 * Real.sqrt 2 * Real.sqrt
        (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4) +
      |a 1 - 2| := by
  have htan := sqrt15_tangent (a 1 - 1)
  have henergy := jointClient_energyTerm_le a
  have habs := neg_le_abs (a 1 - 2)
  nlinarith

/-- The displayed field is a global minimum over every horizontally constant
absorbing field on `rect22`, not merely over a one-parameter subfamily. -/
theorem rect22_jointClient_optimal_jointDualValue_le (a : Fin 3 → ℝ) :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
        jointClientSource jointClientOptimalA ≤
      joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
        jointClientSource a := by
  rw [rect22_jointClient_optimal_jointDualValue, rect22_jointClient_jointDualValue]
  exact jointClient_optimal_lower a

/-- Equality in the global field minimization forces all three row heights. -/
theorem rect22_jointClient_jointDualValue_eq_optimal_iff (a : Fin 3 → ℝ) :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
        jointClientSource a = 1 + Real.sqrt 15 ↔
      a = jointClientOptimalA := by
  constructor
  · intro heq
    rw [rect22_jointClient_jointDualValue] at heq
    have htan := sqrt15_tangent (a 1 - 1)
    have henergy := jointClient_energyTerm_le a
    have habs := neg_le_abs (a 1 - 2)
    have henergy_eq :
        4 * Real.sqrt (1 + (a 1 - 1) ^ 2) =
          4 * Real.sqrt 2 * Real.sqrt
            (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 +
              (a 2 - 1) ^ 2) / 4) := by nlinarith
    have htan_eq : Real.sqrt 15 + (a 1 - 1) =
        4 * Real.sqrt (1 + (a 1 - 1) ^ 2) := by nlinarith
    have hsqrt_eq : Real.sqrt (1 + (a 1 - 1) ^ 2) =
        Real.sqrt 2 * Real.sqrt
          (1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4) := by
      nlinarith
    have hsquare := congrArg (fun x : ℝ => x ^ 2) hsqrt_eq
    have hleft := Real.sq_sqrt (show 0 ≤ 1 + (a 1 - 1) ^ 2 by positivity)
    have hrightTwo := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have hrightS := Real.sq_sqrt (show
      0 ≤ 1 / 2 + ((a 0 - 1) ^ 2 + 2 * (a 1 - 1) ^ 2 + (a 2 - 1) ^ 2) / 4 by
        positivity)
    rw [hleft, mul_pow, hrightTwo, hrightS] at hsquare
    have hxz : (a 0 - 1) ^ 2 + (a 2 - 1) ^ 2 = 0 := by nlinarith
    have hx : a 0 - 1 = 0 := by
      have hx0 : (a 0 - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a 0 - 1), sq_nonneg (a 2 - 1)]
      exact sq_eq_zero_iff.mp hx0
    have hz : a 2 - 1 = 0 := by
      have hz0 : (a 2 - 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a 0 - 1), sq_nonneg (a 2 - 1)]
      exact sq_eq_zero_iff.mp hz0
    have huSquare := congrArg (fun x : ℝ => x ^ 2) htan_eq
    have huSqrt := Real.sq_sqrt (show 0 ≤ 1 + (a 1 - 1) ^ 2 by positivity)
    rw [mul_pow, huSqrt] at huSquare
    have huCritical : (Real.sqrt 15 * (a 1 - 1) - 1) ^ 2 = 0 := by
      nlinarith [huSquare, sqrt15_sq]
    have hu : a 1 - 1 = 1 / Real.sqrt 15 := by
      apply (eq_div_iff sqrt15_ne_zero).mpr
      have hc := sq_eq_zero_iff.mp huCritical
      calc
        (a 1 - 1) * Real.sqrt 15 = Real.sqrt 15 * (a 1 - 1) := mul_comm _ _
        _ = 1 := sub_eq_zero.mp hc
    have ha0 : a 0 = 1 := sub_eq_zero.mp hx
    have ha1 : a 1 = 1 + 1 / Real.sqrt 15 := by
      calc
        a 1 = (a 1 - 1) + 1 := by ring
        _ = 1 + 1 / Real.sqrt 15 := by rw [hu]; ring
    have ha2 : a 2 = 1 := sub_eq_zero.mp hz
    funext j
    fin_cases j <;> simp [jointClientOptimalA, ha0, ha1, ha2]
  · intro ha
    rw [ha, rect22_jointClient_optimal_jointDualValue]

/-- The former right-boundary subtraction has joint value `4 * sqrt 3`. -/
theorem rect22_jointClient_rightAbsorption_jointDualValue :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
      jointClientSource (joinedFoldRightAbsorption rect22 jointClientSource) =
      4 * Real.sqrt 3 := by
  rw [rect22_jointClient_jointDualValue
    (joinedFoldRightAbsorption rect22 jointClientSource)]
  norm_num [joinedFoldRightAbsorption, jointClientSource, Fin.last, rect22]
  have h2 : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2]

private lemma sqrt15_le_four : Real.sqrt 15 ≤ 4 := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  nlinarith [sqrt15_sq]

private lemma three_halves_le_sqrt3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Joint minimization strictly improves the old right-corrected value. -/
theorem rect22_jointClient_optimal_lt_rightAbsorption :
    joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
        jointClientSource jointClientOptimalA <
      joinedFoldJointDualValue rect22 jointClientMinus jointClientPlus
        jointClientSource (joinedFoldRightAbsorption rect22 jointClientSource) := by
  rw [rect22_jointClient_optimal_jointDualValue,
    rect22_jointClient_rightAbsorption_jointDualValue]
  nlinarith [sqrt15_le_four, three_halves_le_sqrt3]

/-- The actual doubled gradient-only dual on this nonzero client. -/
theorem rect22_jointClient_horizontalDual :
    joinedFoldHorizontalDual rect22 jointClientMinus jointClientPlus
      jointClientSource = 1 / 2 := by
  let a0 : Fin 3 → ℝ := fun _ => 0
  have habsorbed : joinedFoldAbsorbedSource rect22 jointClientSource a0 =
      jointClientSource := by
    funext x
    simp [a0, joinedFoldAbsorbedSource, joinedFoldHorizontalLift]
  have hdefect : joinedFoldBoundaryDefect rect22 jointClientMinus jointClientPlus
      jointClientSource a0 = -1 := by
    rw [rect22_jointClient_boundaryDefect]
    simp [a0]
  have hresponse := joinedFold_responseDifference_absorbedSource
    rect22 jointClientMinus jointClientPlus jointClientSource a0
  rw [habsorbed, hdefect] at hresponse
  have hdirect :
      vertexInner rect22 jointClientMinus jointClientSource -
        vertexInner rect22 jointClientPlus jointClientSource = -1 := by
    simp only [rect22]
    norm_num [vertexInner, vertexWeight, jointClientMinus, jointClientPlus,
      jointClientBase, jointClientBump, jointClientSource, coordWeight, area,
      center22, Fin.sum_univ_succ, Fin.sum_univ_two, Fintype.sum_prod_type,
      Prod.mk.injEq, Prod.ext_iff, Fin.mk.injEq]
  rw [hdirect] at hresponse
  linarith

/-- Instantiation of the general optimized joint response estimate. -/
theorem rect22_jointClient_optimized_response_bound :
    |2 * joinedFoldHorizontalDual rect22 jointClientMinus jointClientPlus
        jointClientSource| ≤ 1 + Real.sqrt 15 := by
  rw [← rect22_jointClient_optimal_jointDualValue]
  exact abs_two_mul_joinedFoldHorizontalDual_le_jointDualValue
    rect22 jointClientMinus jointClientPlus jointClientSource jointClientOptimalA
      jointClient_agree (by rw [rect22_jointClient_horizontalEnergy]; norm_num)
      (by rw [rect22_jointClient_optimal_sourceNorm]; norm_num)

/-- The finite-cell comparison is strict and is not an equality for the actual
response. -/
theorem rect22_jointClient_response_lt_jointValue :
    |2 * joinedFoldHorizontalDual rect22 jointClientMinus jointClientPlus
        jointClientSource| < 1 + Real.sqrt 15 := by
  rw [rect22_jointClient_horizontalDual]
  norm_num [Real.sqrt_pos.mpr (show (0 : ℝ) < 15 by norm_num)]

end

end SquareIce.CellGrid.Rect
