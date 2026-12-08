import SquareIce.TorusLimit.EvenTorusClusterPatternExchange
import SquareIce.Components.ActualProtectiveCircuitOrientationClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Non-vacuous clients of raw-cluster pattern exchange
The clients use compactness only to produce an actual raw cluster. The local
geometric input is the existing explicit nonconstant `NestedTent` child
component, whose reversal is proved nonidentity. No stationary surrogate,
convergence assertion, or positivity of an uncomputed limiting mass is added.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchangeClient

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
open SquareIce.ActualProtectiveCircuitOrientationClient

noncomputable section

/-- The explicit child as an actual marked odd-face index. -/
def childIndex : OddFaceIndex :=
  ⟨NestedTent.seedChild, NestedTent.oddFace_seedChild⟩

/-- The child-component reversal is not the identity on the explicit actual
ice environment: its odd spin changes from `-1` to `1`. -/
theorem nestedTent_boundedComponentFlip_ne :
    boundedComponentFlip NestedTent.seedChild NestedTent.oddFace_seedChild
      nestedTentEnvironment ≠ nestedTentEnvironment := by
  intro heq
  have hspin : oddSpin (normalizedHeight
      (boundedComponentFlip NestedTent.seedChild NestedTent.oddFace_seedChild
        nestedTentEnvironment)) NestedTent.seedChild = 1 := by
    rw [oddSpin_boundedComponentFlip_seed, if_pos nestedTent_child_finite,
      normalizedHeight_nestedTentEnvironment, NestedTent.oddSpin_seedChild]
    norm_num
  have horig : oddSpin (normalizedHeight nestedTentEnvironment)
      NestedTent.seedChild = -1 := by
    rw [normalizedHeight_nestedTentEnvironment, NestedTent.oddSpin_seedChild]
  rw [heq, horig] at hspin
  norm_num at hspin

/-- The literal nonempty marked-domain event contains the explicit nested-tent
environment; it is not an empty-family or `Set.univ` specialization. -/
theorem nestedTent_mem_goodSeeds_singleton :
    nestedTentEnvironment ∈ {ω : Environment | GoodSeeds {childIndex} ω} := by
  intro j hj
  have hj' : j = childIndex := Finset.mem_singleton.mp hj
  subst j
  exact nestedTent_child_finite

/-- There is a genuine raw even-square cluster realizing the native pattern
exchange on the explicit finite nested-tent component. The radius is the
component's actual finite coordinate bound, not an arbitrary global bound. -/
theorem exists_evenTorusCluster_nestedTent_pattern_exchange :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ) (R : ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      finiteCoordinateBound nestedTent_child_finite ≤ R ∧
      (ρ : Measure Environment).real
          (finiteArrowPattern (arrowBox (R + 3))
            (planePattern (arrowBox (R + 3)) nestedTentEnvironment)) =
        (ρ : Measure Environment).real
          (finiteArrowPattern (arrowBox (R + 3))
            (planePattern (arrowBox (R + 3))
              (boundedComponentFlip NestedTent.seedChild
                NestedTent.oddFace_seedChild nestedTentEnvironment))) := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  let R := finiteCoordinateBound nestedTent_child_finite
  refine ⟨ρ, φ, R, hφ, hρ, le_rfl, ?_⟩
  exact evenTorusCluster_measureReal_nativePattern_eq hφ hρ
    NestedTent.oddFace_seedChild nestedTent_child_finite le_rfl

/-- There is a genuine raw even-square cluster with native flip invariance on
the restriction to the nonempty literal singleton-child `GoodSeeds` event.
The membership witness is separate (`nestedTent_mem_goodSeeds_singleton`), so
this is not an empty-domain application. -/
theorem exists_evenTorusCluster_singletonChild_restricted_flip :
    ∃ (ρ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ) ∧
      MeasurePreserving
        (boundedComponentFlip childIndex.1 childIndex.2)
        ((ρ : Measure Environment).restrict
          {ω : Environment | GoodSeeds {childIndex} ω})
        ((ρ : Measure Environment).restrict
          {ω : Environment | GoodSeeds {childIndex} ω}) := by
  obtain ⟨ρ, φ, hφ, hρ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
  exact ⟨ρ, φ, hφ, hρ,
    evenTorusCluster_measurePreserving_boundedComponentFlip_restrict_goodSeeds
      hφ hρ {childIndex} childIndex⟩

end
end SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchangeClient
