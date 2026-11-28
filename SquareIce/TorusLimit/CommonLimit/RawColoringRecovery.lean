import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy

/-!
# Recovery of the native arrow limit from the colouring limit

A full limit of independently shifted native laws is globally colour-shift
invariant.  Anchoring it therefore recovers a native arrow law, and
`shiftedColoringLaw_injective` proves convergence of the complete arrow
sequence.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Global addition of a colour is continuous in the cylinder topology. -/
lemma continuous_colorTranslation (t : ZMod 3) : Continuous (colorTranslation t) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  have hv : Continuous (fun c : ProperColoring => c.1 v) :=
    (continuous_apply v).comp continuous_subtype_val
  exact (continuous_of_discreteTopology :
    Continuous (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
      (hv.prodMk continuous_const)

/-- Global colour-shift invariance passes to weak clusters. -/
lemma measurePreserving_colorTranslation_of_cluster
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    {φ : ℕ → ℕ} (hlim : Tendsto (ν ∘ φ) atTop (𝓝 μ)) (t : ZMod 3)
    (hshift : ∀ k t, MeasurePreserving (colorTranslation t)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring)) :
    MeasurePreserving (colorTranslation t)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring) := by
  refine ⟨measurable_colorTranslation t, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (ν ∘ φ) μ hlim (continuous_colorTranslation t)
  have hmap (k : ℕ) :
      (ν k).map (continuous_colorTranslation t).measurable.aemeasurable = ν k :=
    ProbabilityMeasure.toMeasure_injective (hshift k t).2
  have hm' := hm.congr' (Filter.Eventually.of_forall fun i => hmap (φ i))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-- Recover convergence of the raw arrow sequence from the full shifted
colouring limit, using only colour-shift invariance and injectivity of the
independently shifted law. -/
theorem tendsto_anchoredEnvironmentLaw_of_tendsto_shiftedColoringLaw
    {πs : ℕ → ProbabilityMeasure Environment} {μ : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto (fun k => shiftedColoringLaw (πs k)) atTop (𝓝 μ))
    (hshift : ∀ t, MeasurePreserving (colorTranslation t)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) :
    Tendsto πs atTop (𝓝 (anchoredEnvironmentLaw μ)) := by
  apply tendsto_of_cluster_eq πs (anchoredEnvironmentLaw μ)
  intro ρ φ hφ hρ
  apply shiftedColoringLaw_injective
  have hsub := tendsto_shiftedColoringLaw (πs ∘ φ) ρ hρ
  have hfull := hlim.comp hφ.tendsto_atTop
  have heq := tendsto_nhds_unique hsub hfull
  rw [shiftedColoringLaw_anchoredEnvironmentLaw μ (fun t => (hshift t).map_eq)]
  exact heq

/-- Complete native-arrow and colouring limits from the finite entropy package
and the sourced maximal-entropy uniqueness input. -/
theorem exists_maximalColoring_and_native_limit
    {πs : ℕ → ProbabilityMeasure Environment} {n : ℕ → ℕ}
    {L : ℕ → ℝ} {htop : ℝ} (U : MaxEntropyColoringUniquenessInput htop)
    (hn : Tendsto n atTop atTop)
    (hstat : ∀ k z, MeasurePreserving (translate z)
      (πs k : Measure Environment) (πs k : Measure Environment))
    (hL : ∀ k, L k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (πs k)) (n k)))
    (hLlim : Tendsto (fun k => L k / (((n k + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 htop)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      IsMaxEntropyColoringLaw htop μ ∧
      (∀ t, MeasurePreserving (colorTranslation t)
        (μ : Measure ProperColoring) (μ : Measure ProperColoring)) ∧
      Tendsto (fun k => shiftedColoringLaw (πs k)) atTop (𝓝 μ) ∧
      Tendsto πs atTop (𝓝 (anchoredEnvironmentLaw μ)) := by
  obtain ⟨μ, hmax, hlim⟩ := exists_isMaxEntropyColoringLaw_and_tendsto U hn
    (ν := fun k => shiftedColoringLaw (πs k)) (L := L)
    (fun k z => measurePreserving_nativeColorTranslate_shiftedColoringLaw
      (πs k) z (hstat k z)) hL hLlim
  have hshift (t : ZMod 3) : MeasurePreserving (colorTranslation t)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring) := by
    apply measurePreserving_colorTranslation_of_cluster (φ := id)
      (by simpa only [Function.comp_id] using hlim) t
    intro k t
    exact measurePreserving_colorTranslation_shiftedColoringLaw (πs k) t
  exact ⟨μ, hmax, hshift, hlim,
    tendsto_anchoredEnvironmentLaw_of_tendsto_shiftedColoringLaw hlim hshift⟩

end
end SquareIce.TorusLimit.M7
