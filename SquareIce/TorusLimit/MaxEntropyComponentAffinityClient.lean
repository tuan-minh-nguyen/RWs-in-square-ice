import SquareIce.TorusLimit.MaxEntropyComponentAffinity
import SquareIce.TorusLimit.EvenTorusFiniteBoxEntropyObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual raw-cluster client for component maximality

The unrestricted positive-even square sequence has a raw weak cluster by
compactness.  Every binary stationary decomposition of its shifted colouring
law has maximal components by the new finite-label/grid argument.  This is a
nonempty client on the actual model, not an assertion of raw convergence.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus
open unitInterval

namespace SquareIce.TorusLimit.M7.ComponentAffinityClient

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.RawConvergence

noncomputable section

/-- A fixed interior coefficient for the actual cluster client. -/
def half : I := ⟨1 / 2, by norm_num⟩

lemma half_pos : 0 < (half : ℝ) := by norm_num [half]
lemma half_lt_one : (half : ℝ) < 1 := by norm_num [half]

/-- There is an actual unrestricted even-square raw cluster such that every
stationary half-mixture decomposition of its shifted colouring law has two
maximal-entropy components.  No convergence or uniqueness of that cluster is
claimed. -/
theorem exists_evenTorus_cluster_with_maximal_mixture_components :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      ∀ {μ ν : ProbabilityMeasure ProperColoring},
        (∀ z, MeasurePreserving (nativeColorTranslate z)
          (μ : Measure ProperColoring) (μ : Measure ProperColoring)) →
        (∀ z, MeasurePreserving (nativeColorTranslate z)
          (ν : Measure ProperColoring) (ν : Measure ProperColoring)) →
        probabilityMix half μ ν = shiftedColoringLaw ρ →
          IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
            IsMaxEntropyColoringLaw boxTopologicalEntropy ν := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  refine ⟨ρ, φ, hφ, hρ, ?_⟩
  intro μ ν hμ hν hmix
  apply maximalStationaryMixtureComponents_boxTopologicalEntropy hμ hν half
    half_pos half_lt_one
  rw [hmix]
  exact isMaxEntropyColoringLaw_shifted_evenTorus_cluster hφ hρ

end
end SquareIce.TorusLimit.M7.ComponentAffinityClient
