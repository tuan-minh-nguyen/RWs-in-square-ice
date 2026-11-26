/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridMeshUniformStoppedIncrementFourth
import SquareIce.Probability.FiniteGridInvariantCorrectorSmallLag

/-!
# Nonconstant-observable client of the stopped fourth-moment lag bound

The vertical period-class observable is nonconstant on two explicit square-ice
environments.  On the genuine finite-grid hit of the unit closed ball with
fallback time one, a further lag of one quarter has stopped fourth moment at
most `537003 / 256`.  The numeric value is the explicit model budget; it is not
an asserted sharp constant or a tightness estimate.
-/

open Filter Finset Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- A concrete nonconstant-observable application.  The hitting time is the
literal corrected finite-grid hit of `Metric.closedBall 0 1` on `{1/2, 1}`
with fallback `1`. -/
theorem verticalPeriodClass_fourth_client
    (i : Axis) (ω : Environment) (start : Lattice) :
    (∫ z, ‖correctedFiniteGridStoppedIncrement
        i (periodClassObservable (0, 1)) ω start
        (Metric.closedBall 0 1) 1 {1 / 2, 1} (1 / 4) z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤ (537003 / 256 : ℝ) ∧
    ∃ η ξ : Environment,
      (periodClassObservable (0, 1)).toFun η ≠
        (periodClassObservable (0, 1)).toFun ξ := by
  refine ⟨?_, periodClassObservable_vertical_nonconstant⟩
  calc
    _ ≤ correctedFiniteGridStoppedFourthBudget
        (periodClassObservable (0, 1)) (1 / 4) :=
      integral_norm_correctedFiniteGridStoppedIncrement_fourth_le_meshUniform
        i (periodClassObservable (0, 1)) ω start
        (Metric.closedBall 0 1) Metric.isClosed_closedBall.measurableSet
        1 {1 / 2, 1} (1 / 4)
    _ = (537003 / 256 : ℝ) := by
      norm_num [correctedFiniteGridStoppedFourthBudget, rateTwoLagFourthMoment,
        periodClassObservable]

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
