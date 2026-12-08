import SquareIce.TorusLimit.EvenTorusClusterPatternExchangeClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Arbitrary clopen events under a raw-cluster native involution

The restricted raw-cluster flip law gives an identity for every clopen event,
not only for the finite height cylinders used to construct that law.  The
conclusion compares the event and its literal image under the involution,
with both intersected with the same unrenormalized `GoodSeeds` event.

This is a bounded local-involution result.  It does not compare two raw
clusters, identify a finite-box marginal, or assert raw convergence.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchange.ArbitraryClopen

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentWitness
open SquareIce.TorusLimit.CommonLimit.FinitePatternExchange
open SquareIce.TorusLimit.RawNativePatternExchange
open SquareIce.TorusLimit.RawNativeWitnessAssembly
open SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchange
open SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchangeClient
open SquareIce.TorusLimit.FlatStar
open SquareIce.ActualProtectiveCircuitOrientationClient

noncomputable section

/-- On every actual unrestricted even-square raw cluster, the native flip at
any marked odd face interchanges every clopen event with its literal image on
the `GoodSeeds` restriction.  No positivity or renormalization is introduced. -/
theorem evenTorusCluster_measureReal_clopen_image_inter_goodSeeds_eq
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (s : Finset OddFaceIndex) (i : OddFaceIndex)
    {A : Set Environment} (hA : IsClopen A) :
    (ρ : Measure Environment).real
        (A ∩ {ω : Environment | GoodSeeds s ω}) =
      (ρ : Measure Environment).real
        ((boundedComponentFlip i.1 i.2 '' A) ∩
          {ω : Environment | GoodSeeds s ω}) := by
  let T : Environment → Environment := boundedComponentFlip i.1 i.2
  let G : Set Environment := {ω : Environment | GoodSeeds s ω}
  have hT : Measurable T := measurable_boundedComponentFlip i.1 i.2
  have himage : T '' A = T ⁻¹' A := by
    ext ω
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      change T (T ξ) ∈ A
      simpa only [T, boundedComponentFlip_boundedComponentFlip] using hξ
    · intro hω
      refine ⟨T ω, hω, ?_⟩
      exact boundedComponentFlip_boundedComponentFlip i.1 i.2 ω
  have hflip :=
    evenTorusCluster_measurePreserving_boundedComponentFlip_restrict_goodSeeds
      hφ hρ s i
  change MeasurePreserving T ((ρ : Measure Environment).restrict G)
    ((ρ : Measure Environment).restrict G) at hflip
  have hmap := congrArg (fun μ : Measure Environment => μ.real A) hflip.map_eq
  rw [map_measureReal_apply hT hA.1.measurableSet,
    measureReal_restrict_apply (hA.1.measurableSet.preimage hT),
    measureReal_restrict_apply hA.1.measurableSet] at hmap
  change (ρ : Measure Environment).real (A ∩ G) =
    (ρ : Measure Environment).real (T '' A ∩ G)
  rw [himage]
  exact hmap.symm

/-- The explicit one-coordinate odd-spin cell at the nested-tent child.  It is
a finite-height clopen, not a new one-source-cell mass computation. -/
def nestedTentSpinClopen : Set Environment :=
  {ω : Environment | oddSpin (normalizedHeight ω) NestedTent.seedChild = -1}

theorem isClopen_nestedTentSpinClopen : IsClopen nestedTentSpinClopen := by
  apply isClopen_of_fixedOn_heights {NestedTent.seedChild}
  intro ω η h
  unfold oddSpin
  rw [h NestedTent.seedChild (Finset.mem_singleton_self _)]

theorem nestedTent_mem_clopen_inter_goodSeeds :
    nestedTentEnvironment ∈
      nestedTentSpinClopen ∩ {ω : Environment | GoodSeeds {childIndex} ω} := by
  refine ⟨?_, nestedTent_mem_goodSeeds_singleton⟩
  change oddSpin (normalizedHeight nestedTentEnvironment) NestedTent.seedChild = -1
  rw [normalizedHeight_nestedTentEnvironment, NestedTent.oddSpin_seedChild]

/-- The native child flip moves the explicit environment out of the chosen
clopen.  Thus the tested event and involution are both nonidentity data. -/
theorem flipped_nestedTent_not_mem_clopen :
    boundedComponentFlip childIndex.1 childIndex.2 nestedTentEnvironment ∉
      nestedTentSpinClopen := by
  intro h
  change oddSpin (normalizedHeight
    (boundedComponentFlip NestedTent.seedChild NestedTent.oddFace_seedChild
      nestedTentEnvironment)) NestedTent.seedChild = -1 at h
  rw [oddSpin_boundedComponentFlip_seed, if_pos nestedTent_child_finite,
    normalizedHeight_nestedTentEnvironment, NestedTent.oddSpin_seedChild] at h
  norm_num at h

/-- A genuine raw even-square cluster realizes the arbitrary-clopen identity
on the explicit nonempty nested-tent spin cell and singleton-child domain. -/
theorem exists_evenTorusCluster_nestedTent_clopen_image_eq :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      (ρ : Measure Environment).real
          (nestedTentSpinClopen ∩
            {ω : Environment | GoodSeeds {childIndex} ω}) =
        (ρ : Measure Environment).real
          ((boundedComponentFlip childIndex.1 childIndex.2 '' nestedTentSpinClopen) ∩
            {ω : Environment | GoodSeeds {childIndex} ω}) := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  exact ⟨ρ, φ, hφ, hρ,
    evenTorusCluster_measureReal_clopen_image_inter_goodSeeds_eq
      hφ hρ {childIndex} childIndex isClopen_nestedTentSpinClopen⟩

end
end SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchange.ArbitraryClopen
