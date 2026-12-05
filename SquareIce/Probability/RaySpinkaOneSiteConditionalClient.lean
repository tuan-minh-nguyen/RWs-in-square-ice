import SquareIce.Probability.RaySpinkaOneSiteConditional

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.OneSiteConditional.Client

open SquareIce.RaySpinka SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.OneSiteConditional

noncomputable section

local instance clientOneSitePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The literal four nearest neighbours of a lattice site. -/
def observedNeighbours (v : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact {east v, north v, west v, south v}

lemma not_mem_observedNeighbours (v : ℤ × ℤ) : v ∉ observedNeighbours v := by
  cases v with
  | mk x y => simp [observedNeighbours, east, north, west, south, Prod.ext_iff] ; omega

lemma mem_observedNeighbours_of_adjacent {v w : ℤ × ℤ}
    (h : ColoringAdjacent v w) : w ∈ observedNeighbours v := by
  rcases h with h | h | h | h
  · subst w
    simp [observedNeighbours]
  · have hw : w = west v := by
      cases v with
      | mk x y => cases w with
        | mk z t => simp [east, west, Prod.ext_iff] at h ⊢; omega
    subst w
    simp [observedNeighbours]
  · subst w
    simp [observedNeighbours]
  · have hw : w = south v := by
      cases v with
      | mk x y => cases w with
        | mk z t => simp [north, south, Prod.ext_iff] at h ⊢; omega
    subst w
    simp [observedNeighbours]

/-- The public posterior theorem instantiated with exactly the four nearest
neighbours, retaining the arbitrary finite pattern and its positive mass. -/
theorem largeDiamond_neighbourhood_oneSite_posterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (v : ℤ × ℤ) (ξ : ℤ × ℤ → ZMod 3)
    (hpos : 0 < (μ : Measure ProperColoring).real
      (finiteColoringCylinder (observedNeighbours v) ξ)) (a : ZMod 3) :
    (μ : Measure ProperColoring).real
        (finiteColoringCylinder (insert v (observedNeighbours v))
          (Function.update ξ v a)) =
      (μ : Measure ProperColoring).real
          (finiteColoringCylinder (observedNeighbours v) ξ) *
        if OneSiteCompatible v ξ a then ((oneSiteAllowed v ξ).card : ℝ)⁻¹ else 0 := by
  exact largeDiamond_oneSite_posterior hμ (observedNeighbours v) ξ v
    (not_mem_observedNeighbours v) (fun w hw => mem_observedNeighbours_of_adjacent hw)
    hpos a

end
end SquareIce.RaySpinka.OneSiteConditional.Client
