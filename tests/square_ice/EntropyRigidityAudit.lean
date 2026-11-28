import SquareIce
import SquareIce.TorusLimit.EntropyRigidity


open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce.TorusLimit.FiniteEntropy

/-- On a one-point finite type, all probability laws are equal. -/
lemma probabilityMeasure_fin_one_subsingleton :
    ∀ ν μ : ProbabilityMeasure (Fin 1), ν = μ := by
  intro ν μ
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro a
  have hset : ({a} : Set (Fin 1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim x a)
  rw [hset]
  simp

/-- A complete invocation on the one-point simplex, including all downstream
convergence corollaries. -/
example :
    ∃ μ : ProbabilityMeasure (Fin 1),
      Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ) ∧
      Tendsto (fun _ : ℕ => ∑ a, |measureMass μ a - measureMass μ a|)
        atTop (𝓝 0) ∧
      Tendsto (fun _ : ℕ => marginal μ (fun _ : Fin 1 => (0 : Fin 1)))
        atTop (𝓝 (marginal μ (fun _ : Fin 1 => (0 : Fin 1)))) := by
  let μ : ProbabilityMeasure (Fin 1) := default
  have hμ : IsProbabilityEntropyMaximizerOn Set.univ μ := by
    refine ⟨Set.mem_univ μ, fun ν _ => ?_⟩
    rw [probabilityMeasure_fin_one_subsingleton ν μ]
  have hunique : ∀ ν, IsProbabilityEntropyMaximizerOn (Set.univ :
      Set (ProbabilityMeasure (Fin 1))) ν → ν = μ := by
    intro ν _
    exact probabilityMeasure_fin_one_subsingleton ν μ
  have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ) := by
    apply tendsto_of_probabilityEntropy_tendsto_of_unique_maximizer
      Set.univ μ isClosed_univ hμ hunique (fun _ : ℕ => μ)
    · intro n
      exact Set.mem_univ μ
    · exact tendsto_const_nhds
  refine ⟨μ, hlim, tendsto_sum_abs_measureMass_sub_of_tendsto hlim, ?_⟩
  exact tendsto_marginal_of_tendsto hlim (fun _ : Fin 1 => (0 : Fin 1))

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.TorusLimit.FiniteEntropy.IsProbabilityEntropyMaximizerOn
#print axioms SquareIce.TorusLimit.FiniteEntropy.IsProbabilityEntropyMaximizerOn

#check @SquareIce.TorusLimit.FiniteEntropy.tendsto_of_probabilityEntropy_tendsto_of_unique_maximizer
#print axioms SquareIce.TorusLimit.FiniteEntropy.tendsto_of_probabilityEntropy_tendsto_of_unique_maximizer

#check @SquareIce.TorusLimit.FiniteEntropy.tendsto_measureMass_of_tendsto
#print axioms SquareIce.TorusLimit.FiniteEntropy.tendsto_measureMass_of_tendsto

#check @SquareIce.TorusLimit.FiniteEntropy.tendsto_sum_abs_measureMass_sub_of_tendsto
#print axioms SquareIce.TorusLimit.FiniteEntropy.tendsto_sum_abs_measureMass_sub_of_tendsto

#check @SquareIce.TorusLimit.FiniteEntropy.tendsto_marginal_of_tendsto
#print axioms SquareIce.TorusLimit.FiniteEntropy.tendsto_marginal_of_tendsto

#check @probabilityMeasure_fin_one_subsingleton
#print axioms probabilityMeasure_fin_one_subsingleton
