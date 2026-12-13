import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas
import SquareIce.TorusLimit.CommonLimit.FiniteEntropy

/-!
# Entropy rigidity on a closed set of finite probability laws

This file contains no square-ice model or external uniqueness premise.  It
isolates the general topological step in identifying a sequence of laws by
entropy: if a closed constraint set has a unique finite-Shannon-entropy
maximizer, then every sequence in that set whose entropy tends to the maximum
converges weakly to the maximizer.
-/

open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

namespace SquareIce.TorusLimit.FiniteEntropy

noncomputable section

variable {α : Type*} [Fintype α]
  [TopologicalSpace α] [DiscreteTopology α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- `μ` maximizes finite Shannon entropy on the constraint set `S`. -/
def IsProbabilityEntropyMaximizerOn
    (S : Set (ProbabilityMeasure α)) (μ : ProbabilityMeasure α) : Prop :=
  μ ∈ S ∧ ∀ ν ∈ S, probabilityEntropy ν ≤ probabilityEntropy μ

/-- Entropy convergence forces weak convergence to a unique entropy maximizer
on a closed constraint set. -/
theorem tendsto_of_probabilityEntropy_tendsto_of_unique_maximizer
    (S : Set (ProbabilityMeasure α)) (μ : ProbabilityMeasure α)
    (hS : IsClosed S) (hμ : IsProbabilityEntropyMaximizerOn S μ)
    (hunique : ∀ ν, IsProbabilityEntropyMaximizerOn S ν → ν = μ)
    (ν : ℕ → ProbabilityMeasure α) (hνS : ∀ n, ν n ∈ S)
    (hνentropy : Tendsto (fun n => probabilityEntropy (ν n)) atTop
      (𝓝 (probabilityEntropy μ))) :
    Tendsto ν atTop (𝓝 μ) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, φ, hφ, hρlim⟩ := CompactSpace.tendsto_subseq (ν ∘ ns)
  have hρS : ρ ∈ S := hS.mem_of_tendsto hρlim
    (Filter.Eventually.of_forall fun n => hνS (ns (φ n)))
  have hρentropy₁ :
      Tendsto (fun n => probabilityEntropy (ν (ns (φ n)))) atTop
        (𝓝 (probabilityEntropy ρ)) := by
    simpa only [Function.comp_apply] using tendsto_probabilityEntropy hρlim
  have hρentropy₂ :
      Tendsto (fun n => probabilityEntropy (ν (ns (φ n)))) atTop
        (𝓝 (probabilityEntropy μ)) :=
    hνentropy.comp (hns.comp hφ.tendsto_atTop)
  have hρentropy : probabilityEntropy ρ = probabilityEntropy μ :=
    tendsto_nhds_unique hρentropy₁ hρentropy₂
  have hρmax : IsProbabilityEntropyMaximizerOn S ρ := by
    refine ⟨hρS, fun ξ hξS => ?_⟩
    rw [hρentropy]
    exact hμ.2 ξ hξS
  have hρμ : ρ = μ := hunique ρ hρmax
  subst ρ
  exact ⟨φ, by simpa only [Function.comp_def] using hρlim⟩

/-- Every singleton mass converges under weak convergence of finite laws. -/
theorem tendsto_measureMass_of_tendsto
    {ι : Type*} {F : Filter ι} {ν : ι → ProbabilityMeasure α}
    {μ : ProbabilityMeasure α} (hlim : Tendsto ν F (𝓝 μ)) (a : α) :
    Tendsto (fun i => measureMass (ν i) a) F (𝓝 (measureMass μ a)) :=
  (continuous_measureMass a).continuousAt.tendsto.comp hlim

/-- The sum of absolute atom-mass errors is continuous at a weak limit.  On a
finite discrete type this is the total-variation distance, up to a factor of
two depending on normalization. -/
theorem tendsto_sum_abs_measureMass_sub_of_tendsto
    {ι : Type*} {F : Filter ι} {ν : ι → ProbabilityMeasure α}
    {μ : ProbabilityMeasure α} (hlim : Tendsto ν F (𝓝 μ)) :
    Tendsto (fun i => ∑ a, |measureMass (ν i) a - measureMass μ a|) F (𝓝 0) := by
  have hcoord (a : α) :
      Tendsto (fun i => |measureMass (ν i) a - measureMass μ a|) F (𝓝 0) := by
    have hconst : Tendsto (fun _ : ι => measureMass μ a) F
        (𝓝 (measureMass μ a)) := tendsto_const_nhds
    have h := (tendsto_measureMass_of_tendsto hlim a).sub hconst
    simpa only [sub_self, abs_zero] using h.abs
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun a _ => hcoord a)

omit [Fintype α] in
/-- Deterministic finite marginals preserve weak convergence. -/
theorem tendsto_marginal_of_tendsto
    {β : Type*} [Fintype β]
    [TopologicalSpace β] [DiscreteTopology β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    {ι : Type*} {F : Filter ι} {ν : ι → ProbabilityMeasure α}
    {μ : ProbabilityMeasure α} (hlim : Tendsto ν F (𝓝 μ)) (f : α → β) :
    Tendsto (fun i => marginal (ν i) f) F (𝓝 (marginal μ f)) := by
  have hcont : Continuous f := continuous_of_discreteTopology
  simpa only [marginal] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hlim hcont

end
end SquareIce.TorusLimit.FiniteEntropy
