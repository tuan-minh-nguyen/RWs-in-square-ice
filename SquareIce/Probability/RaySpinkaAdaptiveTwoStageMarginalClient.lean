import SquareIce.Probability.RaySpinkaAdaptiveTwoStageMarginal
import SquareIce.Probability.RaySpinkaAdaptiveTwoStageConditionalClient

/-!
# Non-uniform concrete client for the two-stage marginal tower

A three-point uniform law is mapped to the two distinct diamond colourings
`plus, minus, minus`.  Thus the untouched coordinate has respective masses
`1/3` and `1/3 + 1/3`, with every other point off support.  The actual second
stage retains the pair law and the exact marker expectation; an off-support
point remains at zero.  The charged retained `(plus,plus)` fibre also
instantiates the arbitrary-test conditional tower.

This client remains a finite diamond example.  It says nothing about equality
of the first and newly resampled colourings, spatial independence, nested
splices or infinite-volume mixing.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

private noncomputable instance diamondMarginalColoringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- A visible non-uniform second law: one third of the mass is at plus and two
thirds at minus. -/
noncomputable def diamondNonuniformSecondLaw : PMF (Coloring diamondModel) :=
  (PMF.uniformOfFintype (Fin 3)).map (fun i =>
    if i = 0 then diamondPlus_finite else diamondMinus_finite)

/-- The two-stage law whose untouched second coordinate is the non-uniform
`1/3, 2/3` diamond law. -/
noncomputable def diamondNonuniformTwoStageTripleLaw :
    PMF (Coloring diamondModel × Coloring diamondModel × Coloring diamondModel) :=
  adaptiveExteriorTwoStageIndependentCoupling diamondModel diamondModel
    diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop
    diamondNonuniformSecondLaw

/-- Exact mass at the singleton plus branch. -/
theorem diamondNonuniformSecondLaw_plus :
    diamondNonuniformSecondLaw diamondPlus_finite = (3 : ℝ≥0∞)⁻¹ := by
  classical
  rw [diamondNonuniformSecondLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [PMF.uniformOfFintype_apply, diamondTwoStage_plus_ne_minus]

/-- Exact mass at the doubled minus branch. -/
theorem diamondNonuniformSecondLaw_minus :
    diamondNonuniformSecondLaw diamondMinus_finite = 2 * (3 : ℝ≥0∞)⁻¹ := by
  classical
  rw [diamondNonuniformSecondLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [PMF.uniformOfFintype_apply, diamondTwoStage_plus_ne_minus.symm]
  ring

/-- Every colouring other than the two explicitly named branches is off support. -/
theorem diamondNonuniformSecondLaw_eq_zero_of_ne {d : Coloring diamondModel}
    (hp : d ≠ diamondPlus_finite) (hm : d ≠ diamondMinus_finite) :
    diamondNonuniformSecondLaw d = 0 := by
  classical
  rw [diamondNonuniformSecondLaw, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp [hp, hm]

/-- The singleton branch is genuinely charged. -/
theorem diamondNonuniformSecondLaw_plus_pos :
    0 < diamondNonuniformSecondLaw diamondPlus_finite := by
  rw [diamondNonuniformSecondLaw_plus]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The two branch masses are actually different. -/
theorem diamondNonuniformSecondLaw_plus_ne_minus :
    diamondNonuniformSecondLaw diamondPlus_finite ≠
      diamondNonuniformSecondLaw diamondMinus_finite := by
  rw [diamondNonuniformSecondLaw_plus, diamondNonuniformSecondLaw_minus]
  intro h
  have hr := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_mul] at hr

/-- The retained `(plus,plus)` point of the input pair is charged. -/
theorem diamondNonuniformRetained_plus_plus_pos :
    0 < adaptiveExteriorIndependentCoupling diamondModel diamondModel
      diamondCentreObservation diamondCentreStop diamondNonuniformSecondLaw
        (diamondPlus_finite, diamondPlus_finite) := by
  rw [adaptiveExteriorIndependentCoupling_apply diamondModel diamondModel
    diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive]
  apply ENNReal.mul_pos_iff.mpr
  refine ⟨?_, diamondNonuniformSecondLaw_plus_pos⟩
  rw [PMF.uniformOfFintype_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Exact retained-pair point mass after the second stage. -/
theorem diamondNonuniformTwoStage_retained_plus_plus :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => (z.1, z.2.2)))
        (diamondPlus_finite, diamondPlus_finite) =
      (PMF.uniformOfFintype (Coloring diamondModel) diamondPlus_finite) *
        (3 : ℝ≥0∞)⁻¹ := by
  rw [diamondNonuniformTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_map_retained_independent
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive,
    independentColoringCoupling_apply, diamondNonuniformSecondLaw_plus]

/-- The actual third-coordinate marginal keeps the singleton plus mass. -/
theorem diamondNonuniformTwoStage_third_plus :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => z.2.2))
        diamondPlus_finite = (3 : ℝ≥0∞)⁻¹ := by
  rw [diamondNonuniformTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_map_third,
    diamondNonuniformSecondLaw_plus]

/-- Off-support zeros are retained exactly by the third-coordinate projection. -/
theorem diamondNonuniformTwoStage_third_eq_zero_of_ne {d : Coloring diamondModel}
    (hp : d ≠ diamondPlus_finite) (hm : d ≠ diamondMinus_finite) :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => z.2.2)) d = 0 := by
  rw [diamondNonuniformTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_map_third,
    diamondNonuniformSecondLaw_eq_zero_of_ne hp hm]

/-- The marker expectation under the literal non-uniform second law is exactly
the real value of `1/3`. -/
theorem diamondNonuniformSecondLaw_expect_plus_marker :
    Coupling.expect diamondNonuniformSecondLaw
        (fun d => if d = diamondPlus_finite then (1 : ℝ) else 0) =
      ((3 : ℝ≥0∞)⁻¹).toReal := by
  classical
  rw [Coupling.expect, Finset.sum_eq_single diamondPlus_finite]
  · simp [diamondNonuniformSecondLaw_plus]
  · intro d _hd hd
    simp [hd]
  · simp

/-- The same nonzero marker expectation is retained unconditionally after both
adaptive steps. -/
theorem diamondNonuniformTwoStage_third_expect_plus_marker :
    Coupling.expect diamondNonuniformTwoStageTripleLaw
        (fun z => if z.2.2 = diamondPlus_finite then (1 : ℝ) else 0) =
      ((3 : ℝ≥0∞)⁻¹).toReal := by
  rw [diamondNonuniformTwoStageTripleLaw]
  exact (adaptiveExteriorTwoStageIndependentCoupling_third_expect
    diamondModel diamondModel diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop diamondNonuniformSecondLaw
    (fun d => if d = diamondPlus_finite then (1 : ℝ) else 0)).trans
      diamondNonuniformSecondLaw_expect_plus_marker

/-- The charged retained `(plus,plus)` event has the literal outer-east fibre
conditional law for an arbitrary middle-colouring observable. -/
theorem diamondNonuniformTwoStage_conditional_plus_plus
    (F : Coloring diamondModel → ℝ) :
    (Coupling.expect diamondNonuniformTwoStageTripleLaw
        (fun z => if z.1 = diamondPlus_finite ∧ z.2.2 = diamondPlus_finite
          then F z.2.1 else 0)) /
      (adaptiveExteriorIndependentCoupling diamondModel diamondModel
        diamondCentreObservation diamondCentreStop diamondNonuniformSecondLaw
        (diamondPlus_finite, diamondPlus_finite)).toReal =
    Coupling.expect
      (fiberResamplingLaw diamondModel
        (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
        (observedPattern diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
          diamondPlus_finite)) F := by
  exact adaptiveExteriorSecondStage_normalized_conditional_expect
    (adaptiveExteriorIndependentCoupling diamondModel diamondModel
      diamondCentreObservation diamondCentreStop diamondNonuniformSecondLaw)
    diamondOuterEastObservation diamondOuterEastStop diamondPlus_finite
    diamondPlus_finite diamondNonuniformRetained_plus_plus_pos F

end

end SquareIce.RaySpinka
