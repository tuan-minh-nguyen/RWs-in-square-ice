import SquareIce.TorusLimit.RawNativeWitnessAssembly

set_option autoImplicit false
set_option warningAsError true

/-!
# Local pattern exchange on every raw even-square cluster
The exact finite-torus pattern exchange is unconditional. Consequently it
passes not only to a hypothetical arbitrary-rectangle limit, but to *every*
weak cluster of the actual unrestricted positive-even square sequence. This
file removes the arbitrary-rectangle/full-sequence premise from the public
cluster statement. It does not assert that the raw sequence converges or
that two different clusters have the same law.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchange

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentWitness
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.TorusLimit.CommonLimit.FinitePatternExchange
open SquareIce.TorusLimit.RawNativePatternExchange
open SquareIce.TorusLimit.RawNativeWitnessAssembly
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip

noncomputable section

/-- **Unrestricted raw-cluster local pattern exchange.** If two actual
full-plane ice environments agree outside a finite coordinate box, the two
prescribed arrow patterns on its fixed two-layer enlargement have exactly the
same mass under every weak cluster of `evenTorusProbability`.

The only premises are strict monotonicity and weak convergence of the actual
raw subsequence. In particular there is no rectangular-limit, winding,
balancedness, maximal-entropy-uniqueness, or full-sequence hypothesis. -/
theorem evenTorusCluster_measureReal_embeddedPattern_eq
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (ω η : Environment) {R : ℕ}
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x) :
    (ρ : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 2))
          (planePattern (arrowBox (R + 2)) ω)) =
      (ρ : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 2))
          (planePattern (arrowBox (R + 2)) η)) := by
  apply measureReal_eq_of_tendsto_of_eventually_eq hρ
    (isClopen_finiteArrowPattern _ _) (isClopen_finiteArrowPattern _ _)
  filter_upwards [hφ.tendsto_atTop.eventually
    (eventually_torusMeasureReal_embeddedPattern_eq ω η hdiff)] with k hk
  simpa only [Function.comp_def, evenTorusProbability_eq_torusProbability] using hk

/-- The same local pattern exchange after rewriting the prescribed arrow box
as its exact normalized-height cylinder. -/
theorem evenTorusCluster_measureReal_embeddedHeightCylinder_eq
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (ω η : Environment) {R : ℕ}
    (hdiff : ∀ i x, x ∉ boxFaces R → arrow i ω x = arrow i η x) :
    (ρ : Measure Environment).real
        (ComponentBandBridge.heightCylinder (heightArrowBox (R + 2))
          (fun x => normalizedHeight ω x.1)) =
      (ρ : Measure Environment).real
        (ComponentBandBridge.heightCylinder (heightArrowBox (R + 2))
          (fun x => normalizedHeight η x.1)) := by
  have h := evenTorusCluster_measureReal_embeddedPattern_eq hφ hρ ω η hdiff
  rwa [finiteArrowPattern_arrowBox_eq_heightCylinder,
    finiteArrowPattern_arrowBox_eq_heightCylinder] at h

/-- **Raw-cluster native bounded-component pattern exchange.** Reversing any
actual finite component preserves the mass of its prescribed enlarged arrow
pattern under every raw even-square weak cluster. -/
theorem evenTorusCluster_measureReal_nativePattern_eq
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    {seed : Lattice} (hseed : OddFace seed)
    {ω : Environment} (hC : FiniteComponentAt seed ω) {R : ℕ}
    (hR : finiteCoordinateBound hC ≤ R) :
    (ρ : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 3))
          (planePattern (arrowBox (R + 3)) ω)) =
      (ρ : Measure Environment).real
        (finiteArrowPattern (arrowBox (R + 3))
          (planePattern (arrowBox (R + 3))
            (boundedComponentFlip seed hseed ω))) := by
  apply evenTorusCluster_measureReal_embeddedPattern_eq hφ hρ
  intro i x hx
  exact arrow_boundedComponentFlip_eq_outside hseed hC hR i x hx

/-- **Raw-cluster fixed-box native-flip equality.**  The deterministic common
box event and its native FlipBoxEvent counterpart have equal real measure for
every actual raw even-square cluster.  Finite-height-pattern exhaustion is
performed at the limiting law; no interchange of an infinite pattern family
with weak convergence is used. -/
theorem evenTorusCluster_nativeFlipBoxEvent_measureReal_eq
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (s : Finset OddFaceIndex) (i : OddFaceIndex)
    {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders) (R : ℕ) :
    (ρ : Measure Environment).real (NativeFlipBoxEvent s i R C) =
      (ρ : Measure Environment).real (OriginalBoxEvent s i R C) := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  let K := boxFaces (R + 1) ∪ J
  let B := coordinateBound K
  let r := 2 * R + B
  let N := r + 3
  let L := heightArrowBox N
  let μ : Measure Environment := ρ
  have hKr : K ⊆ boxFaces r := by
    dsimp only [r, B]
    exact subset_boxFaces_add_coordinateBound K (2 * R)
  have hKL : K ⊆ L := by
    intro z hz
    apply boxFaces_subset_heightArrowBox N
    apply boxFaces_mono (show r ≤ N by dsimp only [N]; omega)
    exact hKr hz
  have hL : boxFaces (R + 1) ⊆ L := by
    intro z hz
    apply boxFaces_subset_heightArrowBox N
    apply boxFaces_mono (show R + 1 ≤ N by dsimp only [N, r, B]; omega)
    exact hz
  have hNativeK : ∀ ω η : Environment, (∀ z ∈ K,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ NativeFlipBoxEvent s i R C ↔ ω ∈ NativeFlipBoxEvent s i R C) := by
    intro ω η hagree
    exact nativeFlipBoxEvent_congr_of_agree hlocal
      (by simpa only [K] using hagree)
  have hOriginalK : ∀ ω η : Environment, (∀ z ∈ K,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ OriginalBoxEvent s i R C ↔ ω ∈ OriginalBoxEvent s i R C) := by
    intro ω η hagree
    exact originalBoxEvent_congr_of_agree hlocal
      (by simpa only [K] using hagree)
  have hNativeL : ∀ ω η : Environment, (∀ z ∈ L,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ NativeFlipBoxEvent s i R C ↔ ω ∈ NativeFlipBoxEvent s i R C) := by
    intro ω η hagree
    apply hNativeK
    intro z hz
    exact hagree z (hKL hz)
  have hOriginalL : ∀ ω η : Environment, (∀ z ∈ L,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ OriginalBoxEvent s i R C ↔ ω ∈ OriginalBoxEvent s i R C) := by
    intro ω η hagree
    apply hOriginalK
    intro z hz
    exact hagree z (hKL hz)
  change μ.real (NativeFlipBoxEvent s i R C) = μ.real (OriginalBoxEvent s i R C)
  have hdecompN : μ.real (NativeFlipBoxEvent s i R C) =
      ∑ a ∈ RealizedHeightPatternsFor L
        (fun ω => ω ∈ NativeFlipBoxEvent s i R C),
        μ.real (ComponentBandBridge.heightCylinder L a) := by
    simpa only [Set.ofPred_mem_eq] using
      measureReal_setOf_eq_sum_realizedHeightPatternsFor (μ := μ) L
        (fun ω => ω ∈ NativeFlipBoxEvent s i R C) hNativeL
  have hdecompO : μ.real (OriginalBoxEvent s i R C) =
      ∑ a ∈ RealizedHeightPatternsFor L
        (fun ω => ω ∈ OriginalBoxEvent s i R C),
        μ.real (ComponentBandBridge.heightCylinder L a) := by
    simpa only [Set.ofPred_mem_eq] using
      measureReal_setOf_eq_sum_realizedHeightPatternsFor (μ := μ) L
        (fun ω => ω ∈ OriginalBoxEvent s i R C) hOriginalL
  rw [hdecompN, hdecompO]
  refine Finset.sum_bij
    (fun a ha => HeightRestriction L (boundedComponentFlip i.1 i.2
      (realizedPatternWitness ha))) ?_ ?_ ?_ ?_
  · intro a ha
    let ω := realizedPatternWitness ha
    have hω := realizedPatternWitness_property ha
    apply mem_realizedHeightPatternsFor.mpr
    refine ⟨boundedComponentFlip i.1 i.2 ω, ?_, rfl⟩
    exact (mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent s i R C ω).mp hω
  · intro a₁ ha₁ a₂ ha₂ heq
    let ω₁ := realizedPatternWitness ha₁
    let ω₂ := realizedPatternWitness ha₂
    let ξ₁ := boundedComponentFlip i.1 i.2 ω₁
    let ξ₂ := boundedComponentFlip i.1 i.2 ω₂
    have hM₁ := (realizedPatternWitness_property ha₁).1
    have hMξ₁ : MarkedComponentsContainedInBox s i R ξ₁ :=
      (markedComponentsContainedInBox_boundedComponentFlip_iff s i R ω₁).mpr hM₁
    have hafter : HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₁) =
        HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₂) :=
      heightRestriction_boundedComponentFlip_eq_of_marked hL hMξ₁ heq
    calc
      a₁ = HeightRestriction L ω₁ := (realizedPatternWitness_heightRestriction ha₁).symm
      _ = HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₁) := by
        simp only [ξ₁, boundedComponentFlip_boundedComponentFlip]
      _ = HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₂) := hafter
      _ = HeightRestriction L ω₂ := by
        simp only [ξ₂, boundedComponentFlip_boundedComponentFlip]
      _ = a₂ := realizedPatternWitness_heightRestriction ha₂
  · intro b hb
    let η := realizedPatternWitness hb
    let ω := boundedComponentFlip i.1 i.2 η
    let a := HeightRestriction L ω
    have hη := realizedPatternWitness_property hb
    have hωNative : ω ∈ NativeFlipBoxEvent s i R C := by
      apply (mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent s i R C ω).mpr
      simpa only [ω, boundedComponentFlip_boundedComponentFlip] using hη
    have ha : a ∈ RealizedHeightPatternsFor L
        (fun ω => ω ∈ NativeFlipBoxEvent s i R C) :=
      mem_realizedHeightPatternsFor.mpr ⟨ω, hωNative, rfl⟩
    refine ⟨a, ha, ?_⟩
    let ζ := realizedPatternWitness ha
    have hζspec := realizedPatternWitness_heightRestriction ha
    have hMω : MarkedComponentsContainedInBox s i R ω :=
      (markedComponentsContainedInBox_boundedComponentFlip_iff s i R η).mpr hη.1
    have hagree : HeightRestriction L ω = HeightRestriction L ζ := by
      exact hζspec.symm
    have hafter := heightRestriction_boundedComponentFlip_eq_of_marked hL hMω hagree
    calc
      HeightRestriction L (boundedComponentFlip i.1 i.2 ζ) =
          HeightRestriction L (boundedComponentFlip i.1 i.2 ω) := hafter.symm
      _ = HeightRestriction L η := by
        simp only [ω, boundedComponentFlip_boundedComponentFlip]
      _ = b := realizedPatternWitness_heightRestriction hb
  · intro a ha
    let ω := realizedPatternWitness ha
    have hωspec := realizedPatternWitness_property ha
    have hi := hωspec.1 i (Finset.mem_insert_self i s)
    have hbound : finiteCoordinateBound hi.1 ≤ r := by
      exact (finiteCoordinateBound_le_two_of_containedInBox hi.1 hi.2).trans
        (by dsimp only [r, B]; omega)
    have hm := evenTorusCluster_measureReal_nativePattern_eq hφ hρ i.2 hi.1 hbound
    rw [finiteArrowPattern_arrowBox_eq_heightCylinder,
      finiteArrowPattern_arrowBox_eq_heightCylinder] at hm
    change μ.real (ComponentBandBridge.heightCylinder L a) =
      μ.real (ComponentBandBridge.heightCylinder L
        (HeightRestriction L (boundedComponentFlip i.1 i.2 ω)))
    rw [← realizedPatternWitness_heightRestriction ha]
    change μ.real (ComponentBandBridge.heightCylinder L
        (fun x => normalizedHeight (realizedPatternWitness ha) x.1)) =
      μ.real (ComponentBandBridge.heightCylinder L
        (fun x => normalizedHeight (boundedComponentFlip i.1 i.2
          (realizedPatternWitness ha)) x.1))
    simpa only [μ, L, N] using hm

/-- **Restricted native FlipBox invariance of every actual raw cluster.**  The
restricted measure keeps its literal `GoodSeeds` exterior event and its
original normalization as a restriction of `ρ`; no renormalized surrogate or
full-sequence limit is introduced.  Infinite components are handled by the
existing identity branch. -/
theorem evenTorusCluster_measurePreserving_boundedComponentFlip_restrict_goodSeeds
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ))
    (s : Finset OddFaceIndex) (i : OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip i.1 i.2)
      ((ρ : Measure Environment).restrict {ω : Environment | GoodSeeds s ω})
      ((ρ : Measure Environment).restrict {ω : Environment | GoodSeeds s ω}) := by
  apply measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box s i
  intro C hCfin R
  exact evenTorusCluster_nativeFlipBoxEvent_measureReal_eq hφ hρ s i hCfin R

end
end SquareIce.TorusLimit.CommonLimit.RawConvergence.ClusterPatternExchange
