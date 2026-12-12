import SquareIce.Probability.Section3LocalMixing
import SquareIce.Probability.RaySpinkaDiamondLimit
import SquareIce.Probability.RaySpinkaDiamondMass
import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy

/-! # Identification of the limit in Proposition 3.12

Using the finite exploration estimates, we prove convergence on diamonds.
We assume translation invariance of the limit as in Ray–Spinka, after
Theorem 3.1, and uniqueness of the stationary law of maximal entropy as
in their introduction. We prove the entropy bound by counting colourings.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Topology
open Filter MeasureTheory

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open InfiniteVolume TorusLimit TorusLimit.M7 TorusLimit.Entropy TorusLimit.CommonLimit.Bridge
open FiniteNativeLawBridge

/-- Ray–Spinka, p. 5, after Theorem 3.1. We assume only translation
invariance conditional on weak convergence. We prove existence separately. -/
def DiamondLimitStationary : Prop :=
  ∀ μ : ProbabilityMeasure ProperColoring,
    Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ) →
    ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)

/-- We identify the diamond limit with the colouring law of the rectangular
torus limit by maximal entropy. -/
theorem tendsto_largeSourceDomain_shifted_rectangularLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : DiamondLimitStationary)
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) :
    Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop
      (𝓝 (shiftedColoringLaw H.law)) := by
  obtain ⟨μ, hlim⟩ := exists_diamond_limit hC₀ hC hc hb hb₁ hexplore
  have hμ := isMaxEntropyColoringLaw_diamond_limit hlim (hstat μ hlim)
  have heq := U.eq_of_isMaxEntropyColoringLaw hμ
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)
  rwa [heq] at hlim

/-- Proposition 3.12 for the unrestricted rectangular arrow limit. -/
theorem conditionalLocalMixing_rectangularLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : DiamondLimitStationary)
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration t n N C₀ C c b)) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ConditionalLocalMixing D := by
  dsimp only
  apply exists_conditional_covariance_of_RaySpinka _ _ hC₀ hC hc hb hb₁ hexplore
  exact tendsto_largeSourceDomain_shifted_rectangularLaw H U hstat hC₀ hC hc hb hb₁ hexplore

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
