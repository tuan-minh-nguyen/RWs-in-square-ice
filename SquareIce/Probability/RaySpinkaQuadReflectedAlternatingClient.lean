import SquareIce.Probability.RaySpinkaQuadReflectedAlternatingLaw

set_option warningAsError true
set_option autoImplicit false

/-!
# Client for four-source maximal-entropy approximants

This client exposes the exact finite lower package and its weak-cluster
consequences. It does not assert equality with a large-diamond limit, the
balanced anchored-arrow law, a Gibbs/DLR property, local mixing, or O1.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.QuadReflectedAlternating

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Client form of the exact finite four-source lower bound. -/
theorem four_mul_log_alternatingSquareCard_le_boxEntropy_client
    (m : ℕ) (hm : 0 < m) [NeZero (2 * m)] :
    4 * Real.log (alternatingSquareCard m) ≤
      probabilityEntropy (boxLaw (quadReflectedAlternatingLaw m hm) (2 * m - 1)) :=
  four_mul_log_alternatingSquareCard_le_probabilityEntropy_fullPeriod m hm

/-- Every client weak cluster is maximal entropy; no preselected target law is
part of this assertion. -/
theorem exists_maximal_quadReflected_client :
    ∃ (μ : ProbabilityMeasure ProperColoring) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (quadEntropyApproximant ∘ φ) atTop (𝓝 μ) ∧
        IsMaxEntropyColoringLaw boxTopologicalEntropy μ :=
  exists_isMaxEntropyColoringLaw_quadEntropyApproximant_cluster

/-- Full convergence remains conditional on the explicitly named external
maximal-entropy uniqueness premise. -/
theorem exists_maximal_quadReflected_limit_client
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
        Tendsto quadEntropyApproximant atTop (𝓝 μ) :=
  exists_isMaxEntropyColoringLaw_and_tendsto_quadEntropyApproximant U

end
end SquareIce.RaySpinka.QuadReflectedAlternating
