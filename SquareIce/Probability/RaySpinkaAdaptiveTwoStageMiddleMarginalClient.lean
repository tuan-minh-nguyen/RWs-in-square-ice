import SquareIce.Probability.RaySpinkaAdaptiveTwoStageMiddleMarginal
import SquareIce.Probability.RaySpinkaAdaptiveTwoStageMarginalClient

/-!
# Actual outer-east middle-fibre and marginal calculations

The middle/third projection of the concrete nonuniform two-stage law is first
identified with the old outer-east one-stage law and then with the exact product
of the uniform middle law and the retained `1/3,2/3` third law.  On a charged
retained plus point, the actual outer-east extension fibre charges both the
plus and minus middle colourings.  Repeating the centre observation instead
gives a zero first/middle point mass although both marginals are uniform and
charged, an explicit joint-independence failure.

No nested spatial resampling, infinite-volume mixing, or independence theorem
for arbitrary observables of one colouring is claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

private noncomputable instance diamondMiddleMarginalColoringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The literal newly resampled middle law on the charged outer-east fibre
selected by the retained plus colouring. -/
noncomputable def diamondOuterEastPlusMiddleLaw : PMF (Coloring diamondModel) :=
  fiberResamplingLaw diamondModel
    (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
    (observedPattern diamondModel
      (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
      diamondPlus_finite)

/-- The contrasting newly resampled middle law on the retained plus fibre when
the centre, rather than outer east, is revealed at the second stage. -/
noncomputable def diamondRepeatedCentrePlusMiddleLaw : PMF (Coloring diamondModel) :=
  fiberResamplingLaw diamondModel
    (diamondCentreObservation (diamondCentreStop diamondPlus_finite))
    (observedPattern diamondModel
      (diamondCentreObservation (diamondCentreStop diamondPlus_finite))
      diamondPlus_finite)

/-- The concrete middle/third projection is exactly the old one-stage PMF for
outer-east exploration, retaining the nonuniform second-coordinate law. -/
theorem diamondNonuniformTwoStage_middle_third_eq_old_outerEast :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => (z.2.1, z.2.2))) =
      adaptiveExteriorIndependentCoupling diamondModel diamondModel
        diamondOuterEastObservation diamondOuterEastStop diamondNonuniformSecondLaw := by
  exact adaptiveExteriorTwoStageIndependentCoupling_map_middle_third
    diamondModel diamondModel diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
    diamondNonuniformSecondLaw

/-- The same concrete middle/third projection is the exact independent product
of the uniform middle law and the original nonuniform third law. -/
theorem diamondNonuniformTwoStage_middle_third_independent :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => (z.2.1, z.2.2))) =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring diamondModel))
        diamondNonuniformSecondLaw := by
  exact adaptiveExteriorTwoStageIndependentCoupling_map_middle_third_independent
    diamondModel diamondModel diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
    diamondOuterEastStop_adaptive diamondNonuniformSecondLaw

/-- The retained first and newly sampled middle laws agree exactly on the
actual nonuniform two-stage client. -/
theorem diamondNonuniformTwoStage_first_eq_middle :
    diamondNonuniformTwoStageTripleLaw.map (fun z => z.1) =
      diamondNonuniformTwoStageTripleLaw.map (fun z => z.2.1) := by
  exact adaptiveExteriorTwoStageIndependentCoupling_map_first_eq_middle
    diamondModel diamondModel diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
    diamondOuterEastStop_adaptive diamondNonuniformSecondLaw

/-- A nonzero middle/third point mass: the plus middle is uniform while the
retained third plus has its exact mass `1/3`. -/
theorem diamondNonuniformTwoStage_middle_plus_third_plus :
    (diamondNonuniformTwoStageTripleLaw.map (fun z => (z.2.1, z.2.2)))
        (diamondPlus_finite, diamondPlus_finite) =
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ := by
  rw [diamondNonuniformTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_middle_third_apply
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
      diamondOuterEastStop_adaptive,
    PMF.uniformOfFintype_apply, diamondNonuniformSecondLaw_plus]

/-- Exact plus mass in the selected outer-east middle fibre. -/
theorem diamondOuterEastPlusMiddleLaw_plus :
    diamondOuterEastPlusMiddleLaw diamondPlus_finite =
      (Fintype.card (Extension diamondModel
        (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
        (restrict (diamondOuterEastObservation
          (diamondOuterEastStop diamondPlus_finite)) diamondPlus_finite.1)) : ℝ≥0∞)⁻¹ := by
  exact fiberResamplingLaw_apply_observed diamondModel
    (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
    diamondPlus_finite

/-- The distinct minus colouring lies in the same outer-east fibre and has the
same reciprocal-cardinality mass. -/
theorem diamondOuterEastPlusMiddleLaw_minus :
    diamondOuterEastPlusMiddleLaw diamondMinus_finite =
      (Fintype.card (Extension diamondModel
        (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
        (restrict (diamondOuterEastObservation
          (diamondOuterEastStop diamondPlus_finite)) diamondPlus_finite.1)) : ℝ≥0∞)⁻¹ := by
  have hp : observedPattern diamondModel
      (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
      diamondPlus_finite =
    observedPattern diamondModel
      (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
      diamondMinus_finite :=
    (adaptiveExteriorSummary_eq_observedPattern_iff
      diamondOuterEastObservation diamondOuterEastStop diamondOuterEastStop_adaptive
      diamondPlus_finite diamondMinus_finite).mp diamondOuterEastSummary_plus_eq_minus
  have hrestrict : restrict
      (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
      diamondPlus_finite.1 =
    restrict (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
      diamondMinus_finite.1 := congrArg Subtype.val hp
  rw [diamondOuterEastPlusMiddleLaw, fiberResamplingLaw_apply_observed_of,
    if_pos hp.symm, ← hrestrict]

/-- Both named middle points are charged by the literal outer-east fibre. -/
theorem diamondOuterEastPlusMiddleLaw_charged :
    0 < diamondOuterEastPlusMiddleLaw diamondPlus_finite ∧
      0 < diamondOuterEastPlusMiddleLaw diamondMinus_finite ∧
      diamondPlus_finite ≠ diamondMinus_finite := by
  rw [diamondOuterEastPlusMiddleLaw_plus, diamondOuterEastPlusMiddleLaw_minus]
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _), diamondTwoStage_plus_ne_minus⟩

/-- Repeated-centre resampling has an exact zero at the distinct middle minus
colouring: it is outside the retained plus centre fibre. -/
theorem diamondRepeatedCentrePlusMiddleLaw_minus :
    diamondRepeatedCentrePlusMiddleLaw diamondMinus_finite = 0 := by
  have hne : observedPattern diamondModel
      (diamondCentreObservation (diamondCentreStop diamondPlus_finite))
      diamondMinus_finite ≠
    observedPattern diamondModel
      (diamondCentreObservation (diamondCentreStop diamondPlus_finite))
      diamondPlus_finite := by
    intro hp
    apply diamondCentreSummary_plus_ne_minus
    exact ((adaptiveExteriorSummary_eq_observedPattern_iff
      diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
      diamondPlus_finite diamondMinus_finite).mpr hp.symm)
  rw [diamondRepeatedCentrePlusMiddleLaw, fiberResamplingLaw_apply_observed_of,
    if_neg hne]

/-- Consequently the retained-first/middle projection has exactly zero mass at
`(plus,minus)` for the repeated-centre two-stage law. -/
theorem diamondRepeatedCentre_first_middle_plus_minus_zero :
    (diamondRepeatedCentreTripleLaw.map (fun z => (z.1, z.2.1)))
      (diamondPlus_finite, diamondMinus_finite) = 0 := by
  rw [PMF.map_apply, ENNReal.tsum_eq_zero]
  rintro ⟨a, b, d⟩
  by_cases hab : (diamondPlus_finite, diamondMinus_finite) = (a, b)
  · rw [if_pos hab]
    injection hab with ha hb
    subst a
    subst b
    rw [diamondRepeatedCentreTripleLaw,
      adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
        diamondModel diamondModel diamondCentreObservation diamondCentreStop
        diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
        diamondCentreStop_adaptive,
      if_neg diamondCentreSummary_plus_ne_minus.symm]
  · rw [if_neg hab]

/-- The zero off-fibre point is a genuine independence failure: both retained
first and middle marginals charge their respective points. -/
theorem diamondRepeatedCentre_first_middle_independence_failure :
    0 < (diamondRepeatedCentreTripleLaw.map (fun z => z.1)) diamondPlus_finite *
        (diamondRepeatedCentreTripleLaw.map (fun z => z.2.1)) diamondMinus_finite ∧
      (diamondRepeatedCentreTripleLaw.map (fun z => (z.1, z.2.1)))
        (diamondPlus_finite, diamondMinus_finite) = 0 := by
  refine ⟨?_, diamondRepeatedCentre_first_middle_plus_minus_zero⟩
  rw [show diamondRepeatedCentreTripleLaw.map (fun z => z.1) =
      PMF.uniformOfFintype (Coloring diamondModel) from
    adaptiveExteriorTwoStageIndependentCoupling_map_first
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
      diamondAdaptiveExteriorSecondLaw,
    show diamondRepeatedCentreTripleLaw.map (fun z => z.2.1) =
      PMF.uniformOfFintype (Coloring diamondModel) from
    adaptiveExteriorTwoStageIndependentCoupling_map_middle
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
      diamondCentreStop_adaptive diamondAdaptiveExteriorSecondLaw]
  simp only [PMF.uniformOfFintype_apply]
  exact ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _),
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)⟩

end

end SquareIce.RaySpinka
