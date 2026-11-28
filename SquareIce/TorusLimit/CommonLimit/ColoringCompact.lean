import SquareIce.TorusLimit.CommonLimit.BoxCluster

/-!
# Compactness and sequential convergence of proper-colouring laws

Properness is a closed cylinder condition.  Native translation is continuous,
so stationarity passes to weak clusters.  A uniqueness statement for all weak
clusters implies convergence of the complete sequence.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Proper three-colourings form a closed subset of the compact cylinder space. -/
lemma isClosed_setOf_isProperColoring :
    IsClosed {c : Lattice → ZMod 3 | IsProperColoring c} := by
  have hset : {c : Lattice → ZMod 3 | IsProperColoring c} =
      ⋂ v, ({c : Lattice → ZMod 3 | c (east v) ≠ c v} ∩
        {c : Lattice → ZMod 3 | c (north v) ≠ c v}) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, IsProperColoring]
  rw [hset]
  apply isClosed_iInter
  intro v
  apply IsClosed.inter
  · have hclosed : IsClosed ((fun c : Lattice → ZMod 3 => (c (east v), c v)) ⁻¹'
        {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2}) :=
      IsClosed.preimage ((continuous_apply (east v)).prodMk (continuous_apply v))
        (isClosed_discrete _)
    exact hclosed
  · have hclosed : IsClosed ((fun c : Lattice → ZMod 3 => (c (north v), c v)) ⁻¹'
        {p : ZMod 3 × ZMod 3 | p.1 ≠ p.2}) :=
      IsClosed.preimage ((continuous_apply (north v)).prodMk (continuous_apply v))
        (isClosed_discrete _)
    exact hclosed

instance properColoringCompactSpace : CompactSpace ProperColoring :=
  isClosed_setOf_isProperColoring.isClosedEmbedding_subtypeVal.compactSpace

instance properColoringSecondCountableTopology : SecondCountableTopology ProperColoring :=
  TopologicalSpace.secondCountableTopology_induced _ _ (Subtype.val : ProperColoring → _)

instance properColoringPseudoMetrizableSpace : PseudoMetrizableSpace ProperColoring :=
  inferInstance

/-- Native lattice translation is continuous in the proper-colouring cylinder
topology. -/
lemma continuous_nativeColorTranslate (z : Lattice) :
    Continuous (nativeColorTranslate z) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_apply (v + z)).comp continuous_subtype_val

/-- Native stationarity passes to every weak cluster of proper-colouring laws. -/
lemma measurePreserving_nativeColorTranslate_of_cluster
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    {φ : ℕ → ℕ} (hlim : Tendsto (ν ∘ φ) atTop (𝓝 μ)) (z : Lattice)
    (hstat : ∀ k z, MeasurePreserving (nativeColorTranslate z)
      (ν k : Measure ProperColoring) (ν k : Measure ProperColoring)) :
    MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring) := by
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (ν ∘ φ) μ hlim (continuous_nativeColorTranslate z)
  have hmap (k : ℕ) :
      (ν k).map (continuous_nativeColorTranslate z).measurable.aemeasurable = ν k :=
    ProbabilityMeasure.toMeasure_injective (hstat k z).2
  have hm' := hm.congr' (Filter.Eventually.of_forall fun i => hmap (φ i))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-- In a compact first-countable space, a sequence converges if every possible
weak cluster equals one prescribed point. -/
theorem tendsto_of_cluster_eq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X]
    (x : ℕ → X) (μ : X)
    (hunique : ∀ y (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (x ∘ φ) atTop (𝓝 y) → y = μ) :
    Tendsto x atTop (𝓝 μ) := by
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ, hφmem⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨y, ψ, hψ, hlim⟩ := SeqCompactSpace.tendsto_subseq (x ∘ φ)
  have hy : y = μ := by
    apply hunique y (φ ∘ ψ) (hφ.comp hψ)
    simpa only [Function.comp_assoc] using hlim
  subst y
  have hev : ∀ᶠ k in atTop, ((x ∘ φ) ∘ ψ) k ∈ U :=
    hlim.eventually_mem hU
  have hbad : ∀ k, ((x ∘ φ) ∘ ψ) k ∉ U := by
    intro k
    exact hφmem (ψ k)
  obtain ⟨k, hk, hk'⟩ := (hev.and (Filter.Eventually.of_forall hbad)).exists
  exact hk' hk

end
end SquareIce.TorusLimit.M7
