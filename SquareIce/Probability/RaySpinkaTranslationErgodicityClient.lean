import SquareIce.Probability.RaySpinkaTranslationErgodicity

set_option warningAsError true
set_option autoImplicit false

/-! Native checks for the large-diamond translation zero-one law. -/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace SquareIce.RaySpinka.TranslationErgodicityClient

open SquareIce SquareIce.InfiniteVolume RaySpinka
open RaySpinka.TranslationErgodicity
open RaySpinka.ProtectedHistoryTranslation
open RaySpinka.ProtectedHistoryPhase
open RaySpinka.FiniteNativeLawBridge
open RaySpinka.ProtectedIteration.SourceProcess
open TorusLimit

noncomputable section

theorem exists_largeDiamondLimit_translationInvariant_client
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ μ : ProbabilityMeasure M7.ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      ∀ (T : Set M7.ProperColoring), MeasurableSet T →
        (∀ z : Lattice, M7.nativeColorTranslate z ⁻¹' T = T) →
        (μ : Measure M7.ProperColoring).real T = 0 ∨
          (μ : Measure M7.ProperColoring).real T = 1 :=
  exists_largeDiamondLimit_translationInvariant S a₀

theorem largeDiamond_translationInvariant_zero_one_client
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {μ : ProbabilityMeasure M7.ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (T : Set M7.ProperColoring) (hT : MeasurableSet T)
    (hTinv : ∀ z : Lattice, M7.nativeColorTranslate z ⁻¹' T = T) :
    (μ : Measure M7.ProperColoring).real T = 0 ∨
      (μ : Measure M7.ProperColoring).real T = 1 :=
  largeDiamond_measureReal_eq_zero_or_one_translationInvariant S a₀ hμ T hT hTinv

end

end SquareIce.RaySpinka.TranslationErgodicityClient
