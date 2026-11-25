import SquareIce.Probability.RaySpinkaAdaptiveTwoStageConditional
import SquareIce.Probability.RaySpinkaAdaptiveExteriorConditionalClient

/-!
# Concrete two-stage resampling on the finite diamond

The first observation reveals the origin and the second reveals the outer
vertex `(2,0)`; both index types are the nonempty `Unit`.  The explicit plus
and minus colourings have different first summaries but equal second
summaries.  Consequently the two distinct triples with second output plus or
minus are both charged.  Repeating the origin observation at the second stage
instead gives the contrasting exact off-fibre zero.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance diamondTwoStageClientPropDecidable1 (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondTwoStageUnitDecidableEq : DecidableEq Unit :=
  fun a b => diamondTwoStageClientPropDecidable1 (a = b)

private noncomputable instance diamondTwoStageColoringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The second adaptive observation reveals the actual outer-east vertex. -/
def diamondOuterEastObservation : Unit → Unit → DiamondDomain :=
  fun _ _ => diamondOuterEast

/-- The fixed branch carrying the second observation. -/
def diamondOuterEastStop : Coloring diamondModel → Unit := fun _ => ()

/-- Constant stopping makes the outer-east observation compatible. -/
theorem diamondOuterEastStop_adaptive :
    AdaptiveObservationRule diamondOuterEastObservation diamondOuterEastStop := by
  intro _ _ _
  rfl

/-- The first centre observation separates plus/minus, whereas the nonempty
outer-east observation places them in exactly the same second-stage fibre. -/
theorem diamondOuterEastSummary_plus_eq_minus :
    adaptiveExteriorSummary diamondOuterEastObservation diamondOuterEastStop
        diamondPlus_finite =
      adaptiveExteriorSummary diamondOuterEastObservation diamondOuterEastStop
        diamondMinus_finite := by
  apply (adaptiveExteriorSummary_eq_observedPattern_iff
    diamondOuterEastObservation diamondOuterEastStop diamondOuterEastStop_adaptive
    diamondPlus_finite diamondMinus_finite).2
  apply Subtype.ext
  funext u
  change diamondPlus_finite.1 diamondOuterEast = diamondMinus_finite.1 diamondOuterEast
  norm_num [diamondPlus_finite_apply, diamondMinus_finite_apply,
    diamondPlusColor, diamondMinusColor, diamondOuterEast, unitCross,
    diamondOutside, alternatingColor, EvenVertex, parity_simps]

/-- The two observations are genuinely different on this pair: separation at
stage one, common extension fibre at stage two. -/
theorem diamondTwoStage_centre_separates_outerEast_joins :
    adaptiveExteriorSummary diamondCentreObservation diamondCentreStop
        diamondPlus_finite ≠
      adaptiveExteriorSummary diamondCentreObservation diamondCentreStop
        diamondMinus_finite ∧
    adaptiveExteriorSummary diamondOuterEastObservation diamondOuterEastStop
        diamondPlus_finite =
      adaptiveExteriorSummary diamondOuterEastObservation diamondOuterEastStop
        diamondMinus_finite :=
  ⟨diamondCentreSummary_plus_ne_minus, diamondOuterEastSummary_plus_eq_minus⟩

/-- Plus and minus are distinct colourings, not merely distinct names. -/
theorem diamondTwoStage_plus_ne_minus : diamondPlus_finite ≠ diamondMinus_finite := by
  intro h
  apply diamondCentreSummary_plus_ne_minus
  rw [h]

/-- The actual two-stage triple law: centre observation, outer-east
observation, then the retained literal uniform second-coordinate sample. -/
noncomputable def diamondTwoStageTripleLaw :
    PMF (Coloring diamondModel × Coloring diamondModel × Coloring diamondModel) :=
  adaptiveExteriorTwoStageIndependentCoupling diamondModel diamondModel
    diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop
    diamondAdaptiveExteriorSecondLaw

/-- The retained alternating sample has its exact positive uniform mass. -/
theorem diamondAdaptiveExteriorSecondLaw_alternating :
    diamondAdaptiveExteriorSecondLaw diamondCentreAlternating =
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ := by
  exact squareLatticeUniformLaw_apply (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)
    diamondCentreAlternating

/-- The retained alternating sample is genuinely charged. -/
theorem diamondAdaptiveExteriorSecondLaw_alternating_pos :
    0 < diamondAdaptiveExteriorSecondLaw diamondCentreAlternating := by
  rw [diamondAdaptiveExteriorSecondLaw_alternating]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Exact normalized mass of the first of two distinct charged triples. -/
theorem diamondTwoStage_plus_plus_alternating_mass :
    diamondTwoStageTripleLaw
        (diamondPlus_finite, diamondPlus_finite, diamondCentreAlternating) =
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
          (restrict (diamondOuterEastObservation
            (diamondOuterEastStop diamondPlus_finite)) diamondPlus_finite.1)) : ℝ≥0∞)⁻¹ *
        diamondAdaptiveExteriorSecondLaw diamondCentreAlternating := by
  rw [diamondTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
      diamondOuterEastStop_adaptive, if_pos rfl]

/-- Exact normalized mass of the distinct second charged triple. -/
theorem diamondTwoStage_plus_minus_alternating_mass :
    diamondTwoStageTripleLaw
        (diamondPlus_finite, diamondMinus_finite, diamondCentreAlternating) =
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
          (restrict (diamondOuterEastObservation
            (diamondOuterEastStop diamondPlus_finite)) diamondMinus_finite.1)) : ℝ≥0∞)⁻¹ *
        diamondAdaptiveExteriorSecondLaw diamondCentreAlternating := by
  rw [diamondTwoStageTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
      diamondOuterEastStop_adaptive, if_pos diamondOuterEastSummary_plus_eq_minus.symm]

/-- Both distinct triples are charged and their second outputs really differ. -/
theorem diamondTwoStage_charged_distinct_pointEvents :
    0 < diamondTwoStageTripleLaw
        (diamondPlus_finite, diamondPlus_finite, diamondCentreAlternating) ∧
    0 < diamondTwoStageTripleLaw
        (diamondPlus_finite, diamondMinus_finite, diamondCentreAlternating) ∧
    (diamondPlus_finite, diamondPlus_finite, diamondCentreAlternating) ≠
      (diamondPlus_finite, diamondMinus_finite, diamondCentreAlternating) := by
  refine ⟨?_, ?_, ?_⟩
  · exact adaptiveExteriorTwoStageIndependentCoupling_apply_pos
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
      diamondOuterEastStop_adaptive diamondAdaptiveExteriorSecondLaw
      diamondPlus_finite diamondPlus_finite diamondCentreAlternating rfl
      diamondAdaptiveExteriorSecondLaw_alternating_pos
  · exact adaptiveExteriorTwoStageIndependentCoupling_apply_pos
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
      diamondOuterEastStop_adaptive diamondAdaptiveExteriorSecondLaw
      diamondPlus_finite diamondMinus_finite diamondCentreAlternating
      diamondOuterEastSummary_plus_eq_minus.symm
      diamondAdaptiveExteriorSecondLaw_alternating_pos
  · intro h
    exact diamondTwoStage_plus_ne_minus (congrArg (fun q => q.2.1) h)

/-- The native point-conditioning formula on the second of the charged
triples, with the actual one-step diamond pair law as denominator. -/
theorem diamondTwoStage_plus_minus_alternating_point_div :
    Coupling.probability diamondTwoStageTripleLaw
        {(diamondPlus_finite, diamondMinus_finite, diamondCentreAlternating)} /
      Coupling.probability diamondConditionalPairLaw
        {(diamondPlus_finite, diamondCentreAlternating)} =
      (fiberResamplingLaw diamondModel
        (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
        (observedPattern diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
          diamondPlus_finite) diamondMinus_finite).toReal := by
  exact adaptiveExteriorTwoStageIndependentCoupling_probability_point_div
    diamondModel diamondModel diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop diamondCentreStop_adaptive
    diamondAdaptiveExteriorSecondLaw diamondPlus_finite diamondMinus_finite
    diamondCentreAlternating diamondAdaptiveExteriorSecondLaw_alternating_pos

/-- The contrasting two-stage law which repeats the centre observation. -/
noncomputable def diamondRepeatedCentreTripleLaw :
    PMF (Coloring diamondModel × Coloring diamondModel × Coloring diamondModel) :=
  adaptiveExteriorTwoStageIndependentCoupling diamondModel diamondModel
    diamondCentreObservation diamondCentreStop
    diamondCentreObservation diamondCentreStop
    diamondAdaptiveExteriorSecondLaw

/-- Off the second stage's literal extension fibre, the normalized joint point
mass is exactly zero. -/
theorem diamondRepeatedCentre_plus_minus_alternating_mass_zero :
    diamondRepeatedCentreTripleLaw
        (diamondPlus_finite, diamondMinus_finite, diamondCentreAlternating) = 0 := by
  rw [diamondRepeatedCentreTripleLaw,
    adaptiveExteriorTwoStageIndependentCoupling_apply_normalized
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
      diamondCentreStop_adaptive, if_neg diamondCentreSummary_plus_ne_minus.symm]

end

end SquareIce.RaySpinka
