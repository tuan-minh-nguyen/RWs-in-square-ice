import SquareIce.Probability.RaySpinkaHistoryTwoStepSuccess
import SquareIce.Probability.RaySpinkaAdaptiveTwoStageConditionalClient

/-!
# Concrete replay of the history-conditioned second-step arguments

The retained law is the existing non-product diamond conditional pair law.
The second output uses the existing outer-east extension fibre.  The exact
client checks a charged plus/alternating history followed by the distinct
minus colouring, and exercises the complete two-stage success tower.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.HistoryTwoStepSuccessClient

open FiniteColoringModel
open SquareIce.RaySpinka
open SquareIce.RaySpinka.HistoryTwoStepSuccess

noncomputable section

private noncomputable instance diamondHistoryClientColoringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual retained-history law for the existing outer-east second step. -/
noncomputable def diamondRetainedHistoryLaw :
    PMF ((Coloring diamondModel × Coloring diamondModel) × Coloring diamondModel) :=
  historySecondStepLaw diamondConditionalPairLaw fun z =>
    fiberResamplingLaw diamondModel
      (diamondOuterEastObservation (diamondOuterEastStop z.1))
      (observedPattern diamondModel
        (diamondOuterEastObservation (diamondOuterEastStop z.1)) z.1)

/-- Exact mass on a charged retained history and a genuinely different second
colouring.  The right side is the product of the native pair mass and the
native extension-fibre posterior mass. -/
theorem diamondRetainedHistoryLaw_plus_alternating_minus :
    diamondRetainedHistoryLaw
        ((diamondPlus_finite, diamondCentreAlternating), diamondMinus_finite) =
      diamondConditionalPairLaw (diamondPlus_finite, diamondCentreAlternating) *
        fiberResamplingLaw diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
          (observedPattern diamondModel
            (diamondOuterEastObservation (diamondOuterEastStop diamondPlus_finite))
            diamondPlus_finite) diamondMinus_finite := by
  exact historySecondStepLaw_apply diamondConditionalPairLaw _ _ _

/-- The retained marginal is exactly the original diamond pair law. -/
theorem diamondRetainedHistoryLaw_retained :
    diamondRetainedHistoryLaw.map Prod.fst = diamondConditionalPairLaw := by
  exact historySecondStepLaw_map_fst diamondConditionalPairLaw _

/-- The second marginal is exactly the mixture of outer-east fibre laws under
the retained diamond pair law. -/
theorem diamondRetainedHistoryLaw_second :
    diamondRetainedHistoryLaw.map Prod.snd =
      diamondConditionalPairLaw.bind fun z =>
        fiberResamplingLaw diamondModel
          (diamondOuterEastObservation (diamondOuterEastStop z.1))
          (observedPattern diamondModel
            (diamondOuterEastObservation (diamondOuterEastStop z.1)) z.1) := by
  exact historySecondStepLaw_map_snd diamondConditionalPairLaw _

/-- The complete existing two-stage law instantiates the success tower.  Here
the good and success events are both universal, so the required lower bound
is one and the conclusion is a nontrivial elaboration of the real adaptive
statement on named diamond models and observation rules. -/
theorem diamondTwoStage_success_tower_unit :
    1 / 2 ≤ diamondTwoStageTripleLaw.toOuterMeasure Set.univ := by
  apply adaptiveExteriorTwoStageIndependentCoupling_success_lowerBound
    diamondModel diamondModel
    diamondCentreObservation diamondCentreStop
    diamondOuterEastObservation diamondOuterEastStop
    diamondAdaptiveExteriorSecondLaw Set.univ Set.univ 1
  · calc
      1 / 2 ≤ (1 : ℝ≥0∞) := by norm_num
      _ = (adaptiveExteriorIndependentCoupling diamondModel diamondModel
          diamondCentreObservation diamondCentreStop
          diamondAdaptiveExteriorSecondLaw).toOuterMeasure Set.univ :=
        ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).symm
  · intro a d _had _hgood
    have hevent : {b | (a, b, d) ∈
        (Set.univ : Set (Coloring diamondModel × Coloring diamondModel ×
          Coloring diamondModel))} = Set.univ := by
      ext b
      simp
    rw [hevent]
    exact le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
      (Set.subset_univ _)).symm

end

end SquareIce.RaySpinka.HistoryTwoStepSuccessClient
