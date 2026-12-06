import SquareIce.Probability.RaySpinkaQuadTargetLawIdentification

set_option warningAsError true
set_option autoImplicit false

/-!
# Independent client for four-source target-law identification

Every example is on the actual four-source proper-colouring approximants and
the actual native square-ice carrier of the supplied balanced E1 model.
-/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.QuadTargetLawIdentification.Client

open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadTargetLawIdentification
open SquareIce.TorusLimit.Entropy

noncomputable section

/-- The actual native disintegration is continuous, including both arrow
orientations and the origin-colour coordinate. -/
theorem client_continuous_environmentOfColoring : Continuous environmentOfColoring :=
  continuous_environmentOfColoring

/-- The joint disintegration is continuous on the same carrier. -/
theorem client_continuous_disintegration : Continuous coloringIceMeasurableEquiv.symm :=
  continuous_coloringIceMeasurableEquiv_symm

/-- Full convergence is to the supplied balanced E1 model, not to an unnamed
weak cluster and not to a separately postulated arrow law. -/
example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto quadEntropyApproximant atTop (𝓝 (shiftedColoringLaw E.law)) :=
  tendsto_quadEntropyApproximant_shifted_balancedLaw H U E

/-- Cluster-level identification does not assume a previously constructed
full limit. -/
theorem client_clusterIdentification
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : Tendsto (quadEntropyApproximant ∘ φ) atTop (𝓝 μ)) :
    μ = shiftedColoringLaw E.law :=
  quadEntropyApproximant_cluster_eq_shifted_balancedLaw H U E hφ hμ

/-- Native anchored-arrow and joint product-law convergence use the same
sequence and the same supplied E1 model. -/
theorem client_nativeTargetConvergence
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto (fun k => anchoredEnvironmentLaw (quadEntropyApproximant k)) atTop
        (𝓝 E.law) ∧
      Tendsto (fun k => disintegratedColoringLaw (quadEntropyApproximant k)) atTop
        (𝓝 (E.law.prod uniformShiftProbability)) := by
  exact ⟨tendsto_quadEntropyApproximant_anchoredEnvironmentLaw H U E,
    tendsto_quadEntropyApproximant_disintegratedColoringLaw H U E⟩

/-- Independent consumer of the complete target-law package. -/
theorem client_balancedTargetLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto quadEntropyApproximant atTop (𝓝 (shiftedColoringLaw E.law)) ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw E.law) ∧
      Tendsto (fun k => anchoredEnvironmentLaw (quadEntropyApproximant k)) atTop
        (𝓝 E.law) ∧
      Tendsto (fun k => disintegratedColoringLaw (quadEntropyApproximant k)) atTop
        (𝓝 (E.law.prod uniformShiftProbability)) ∧
      Tendsto (fun k => originColorLaw (quadEntropyApproximant k)) atTop
        (𝓝 uniformShiftProbability) :=
  quadEntropyApproximant_balancedTargetLaw H U E

end

end SquareIce.RaySpinka.QuadTargetLawIdentification.Client
