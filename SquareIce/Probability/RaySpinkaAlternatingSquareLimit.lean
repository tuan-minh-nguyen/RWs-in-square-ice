import SquareIce.Probability.RaySpinkaAlternatingSquareEntropy

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.AlternatingBoundaryCount

open SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.TorusLimit
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

lemma tendsto_boxEntropyRatio_entropySquareSide :
    Tendsto (fun k : ℕ => boxEntropyRatio (entropySquareSide k)) atTop
      (𝓝 boxTopologicalEntropy) :=
  tendsto_boxEntropyRatio.comp tendsto_entropySquareSide

lemma tendsto_lowerFactor_mul_classRate :
    Tendsto (fun k => entropyLowerFactor k * chosenClassLogRate k) atTop
      (𝓝 boxTopologicalEntropy) := by
  have h := (tendsto_entropyLowerFactor).mul tendsto_chosenClassLogRate
  simpa only [one_mul] using h

/-- **Exact entropy density of the alternating-boundary square sequence.**
This is the actual `Height01` count, divided by the same `(n+1)^2`
normalization used by `IsMaxEntropyColoringLaw`. -/
theorem tendsto_alternatingSquareLogDensity_entropySquareSide :
    Tendsto (fun k => alternatingSquareLogDensity (entropySquareSide k)) atTop
      (𝓝 boxTopologicalEntropy) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun k => alternatingSquareLogDensity (entropySquareSide k))
    (g := fun k => entropyLowerFactor k * chosenClassLogRate k)
    (h := fun k => boxEntropyRatio (entropySquareSide k))
    tendsto_lowerFactor_mul_classRate tendsto_boxEntropyRatio_entropySquareSide
    (Filter.Eventually.of_forall (fun k => entropyLowerFactor_mul_le k))
    (Filter.Eventually.of_forall (fun k => alternatingSquareLogDensity_le_boxEntropyRatio (entropySquareSide k)))

end
end SquareIce.RaySpinka.AlternatingBoundaryCount
