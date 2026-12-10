import SquareIce.Probability.Section3LocalMixing
import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy

/-! Identification of the cited Ray–Spinka colouring limit with the law
obtained from the rectangular square-ice limit in Proposition 3.12.
We use Ray–Spinka, arXiv:2004.00028v1, Proposition 2.2 and Theorem 3.1,
and the maximal-entropy results recalled in their introduction. -/

set_option autoImplicit false
set_option warningAsError true

open scoped Topology
open Filter MeasureTheory

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open InfiniteVolume TorusLimit TorusLimit.M7 TorusLimit.Entropy TorusLimit.CommonLimit.Bridge
open FiniteNativeLawBridge

/-- We identify the limit of the larger diamonds before applying the
finite-to-plane coupling proof. -/
theorem tendsto_largeSourceDomain_shifted_rectangularLaw
    (H : TorusLimit.RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (ν : ProbabilityMeasure ProperColoring)
    (hν : IsMaxEntropyColoringLaw boxTopologicalEntropy ν)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 ν)) :
    Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop
      (𝓝 (shiftedColoringLaw H.law)) := by
  have heq := U.eq_of_isMaxEntropyColoringLaw hν
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)
  rwa [heq] at hlim

/-- Proposition 3.12 for the manuscript's unrestricted rectangular arrow
limit. The finite coupling estimates, Ray–Spinka colouring limit and
maximal-entropy uniqueness are the cited inputs. -/
theorem conditionalLocalMixing_rectangularLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (ν : ProbabilityMeasure ProperColoring)
    (hν : IsMaxEntropyColoringLaw boxTopologicalEntropy ν)
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 ν))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ConditionalLocalMixing D := by
  dsimp only
  apply exists_conditional_covariance_of_RaySpinka _ _ hC₀ hC hc hb hb₁ hexplore
  exact tendsto_largeSourceDomain_shifted_rectangularLaw H U ν hν hlim

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
