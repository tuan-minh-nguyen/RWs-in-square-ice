import SquareIce.TorusLimit.FiberRadius
import SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.Components.RestrictedGoodSeedsDLR

/-!
# Finite-height locality of native bounded-component flips

The flip at an odd seed is an involution which is the identity on the
infinite-component branch.  On the finite-component branch its component data
are determined by a finite height box.  This file proves the resulting exact
increment formula, finite-cylinder measurability, and global measurability of
the native flip.  No probability law or weak-limit assumption is used.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy

noncomputable section

/-- Agreement on a component-determining box makes the native-flip height
increment at every face exactly equal for the two environments. -/
theorem normalizedHeight_boundedComponentFlip_sub_eq_of_agree_on_box
    {seed : Lattice} (hseed : OddFace seed) {ω η : Environment}
    (hC : FiniteComponentAt seed ω) {R : ℕ}
    (hagree : ∀ z ∈ boxFaces (R + 1), normalizedHeight ω z = normalizedHeight η z)
    (hbox : ContainedInBox R (complementComponent (normalizedHeight ω) seed))
    (z : Lattice) :
    normalizedHeight (boundedComponentFlip seed hseed η) z - normalizedHeight η z =
      normalizedHeight (boundedComponentFlip seed hseed ω) z - normalizedHeight ω z := by
  have hcomp : complementComponent (normalizedHeight η) seed =
      complementComponent (normalizedHeight ω) seed :=
    complementComponent_eq_of_agree_on_box hC hagree hbox
  have hCη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hC
  have hdz := componentData_eq_of_agree_on_box hC hCη hagree hbox z
  have hd0 := componentData_eq_of_agree_on_box hC hCη hagree hbox 0
  rw [normalizedHeight_boundedComponentFlip_of_finite seed hseed η hCη,
    normalizedHeight_boundedComponentFlip_of_finite seed hseed ω hC]
  dsimp only [componentFlip]
  rw [hdz.2.1, hd0.2.1, hdz.2.2.2.2]
  ring

/-- On the bounded-component branch, membership after a native flip in any
height-local event persists on an explicit finite normalized-height cylinder.
The support is the component box together with the event's own support. -/
theorem heightLocallyPersistent_finite_and_nativeFlip_mem
    {seed : Lattice} (hseed : OddFace seed) {C : Set Environment}
    (J : Finset Lattice)
    (hlocal : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C)) :
    HeightLocallyPersistent (fun ω => FiniteComponentAt seed ω ∧
      boundedComponentFlip seed hseed ω ∈ C) := by
  rintro ω ⟨hC, hmem⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1) ∪ J, fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := by
    intro z hz
    exact (hη z (Finset.mem_union_left J hz)).symm
  have hηJ : ∀ z ∈ J, normalizedHeight η z = normalizedHeight ω z := by
    intro z hz
    exact hη z (Finset.mem_union_right _ hz)
  have hcomp : complementComponent (normalizedHeight η) seed =
      complementComponent (normalizedHeight ω) seed :=
    complementComponent_eq_of_agree_on_box hC hagree
      (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, (hlocal (boundedComponentFlip seed hseed ω)
    (boundedComponentFlip seed hseed η) ?_).mpr hmem⟩
  intro z hzJ
  have hinc := normalizedHeight_boundedComponentFlip_sub_eq_of_agree_on_box
    hseed hC hagree (containedInBox_finiteCoordinateBound hC) z
  have hbase := hηJ z hzJ
  linarith

/-- A native-flip preimage of a generating finite height cylinder, restricted
to the bounded-component event, is measurable. -/
theorem measurableSet_finite_and_nativeFlip_mem
    {seed : Lattice} (hseed : OddFace seed) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    MeasurableSet {ω : Environment | FiniteComponentAt seed ω ∧
      boundedComponentFlip seed hseed ω ∈ C} := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  exact measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_finite_and_nativeFlip_mem hseed J hlocal)

/-- The same restricted native-flip preimage is open in the cylinder topology. -/
theorem isOpen_finite_and_nativeFlip_mem
    {seed : Lattice} (hseed : OddFace seed) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    IsOpen {ω : Environment | FiniteComponentAt seed ω ∧
      boundedComponentFlip seed hseed ω ∈ C} := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  exact isOpen_of_heightLocallyPersistent
    (heightLocallyPersistent_finite_and_nativeFlip_mem hseed J hlocal)

/-- The native bounded-component flip is globally measurable, including its
identity branch on infinite components. -/
theorem measurable_boundedComponentFlip
    (seed : Lattice) (hseed : OddFace seed) :
    Measurable (boundedComponentFlip seed hseed) := by
  let hm : @Measurable Environment Environment inferInstance
      (MeasurableSpace.generateFrom finiteHeightCylinders)
      (boundedComponentFlip seed hseed) := by
    apply measurable_generateFrom
    intro C hCfin
    let F : Set Environment := {ω | FiniteComponentAt seed ω}
    have hsplit : boundedComponentFlip seed hseed ⁻¹' C =
        {ω : Environment | FiniteComponentAt seed ω ∧
          boundedComponentFlip seed hseed ω ∈ C} ∪ (C ∩ Fᶜ) := by
      ext ω
      by_cases hC : FiniteComponentAt seed ω
      · simp [F, hC]
      · have hid : boundedComponentFlip seed hseed ω = ω := by
          simp [boundedComponentFlip, hC]
        simp [F, hC, hid]
    rw [hsplit]
    exact (measurableSet_finite_and_nativeFlip_mem hseed hCfin).union
      ((isClopen_of_mem_finiteHeightCylinders hCfin).1.measurableSet.inter
        (measurableSet_finiteComponentAt seed).compl)
  rw [← generateFrom_finiteHeightCylinders] at hm
  exact hm

/-- Finite-height persistence is closed under conjunction, with supports
united rather than replaced by a common predetermined box. -/
theorem heightLocallyPersistent_and {P Q : Environment → Prop}
    (hP : HeightLocallyPersistent P) (hQ : HeightLocallyPersistent Q) :
    HeightLocallyPersistent (fun ω => P ω ∧ Q ω) := by
  rintro ω ⟨hPω, hQω⟩
  obtain ⟨s, hs⟩ := hP ω hPω
  obtain ⟨t, ht⟩ := hQ ω hQω
  refine ⟨s ∪ t, fun η hη => ⟨hs η ?_, ht η ?_⟩⟩
  · intro z hz
    exact hη z (Finset.mem_union_left t hz)
  · intro z hz
    exact hη z (Finset.mem_union_right s hz)

/-- Every finite marked-component event is open, not merely measurable. -/
theorem heightLocallyPersistent_goodSeeds (s : Finset OddFaceIndex) :
    HeightLocallyPersistent (GoodSeeds s) := by
  induction s using Finset.induction_on with
  | empty =>
      intro ω _
      exact ⟨∅, by simp [GoodSeeds]⟩
  | @insert i s hi ih =>
      have hmain : HeightLocallyPersistent (fun ω => FiniteComponentAt i.1 ω ∧
          GoodSeeds s ω) :=
        heightLocallyPersistent_and (heightLocallyPersistent_finiteComponentAt i.1) ih
      change HeightLocallyPersistent (fun ω => ∀ j ∈ insert i s,
        FiniteComponentAt j.1 ω)
      simpa only [GoodSeeds, Finset.forall_mem_insert] using hmain

/-- The full nonidentity native-flip stratum relevant to restricted GoodSeeds
DLR is open whenever the target is a finite height cylinder. -/
theorem isOpen_goodSeeds_finite_and_nativeFlip_mem
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    IsOpen {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
      boundedComponentFlip i.1 i.2 ω ∈ C} := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  exact isOpen_of_heightLocallyPersistent
    (heightLocallyPersistent_and (heightLocallyPersistent_goodSeeds s)
      (heightLocallyPersistent_finite_and_nativeFlip_mem i.2 J hlocal))

/-- Measurability form of the exact restricted nonidentity stratum. -/
theorem measurableSet_goodSeeds_finite_and_nativeFlip_mem
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    MeasurableSet {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
      boundedComponentFlip i.1 i.2 ω ∈ C} :=
  (isOpen_goodSeeds_finite_and_nativeFlip_mem s i hCfin).measurableSet

/-- On the accepted common-limit law, the nonidentity restricted native-flip
stratum has at most the liminf of its actual both-zero-winding torus masses.
This is the open-set half of the missing equimeasure theorem; no reverse
inequality or finite-volume flip invariance is asserted. -/
theorem commonLimit_goodSeeds_finite_nativeFlip_measure_le_liminf
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    (H.law : Measure Environment) {ω : Environment | GoodSeeds s ω ∧
        FiniteComponentAt i.1 ω ∧ boundedComponentFlip i.1 i.2 ω ∈ C} ≤
      atTop.liminf (fun k => (zeroWindingProbability k : Measure Environment)
        {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
          boundedComponentFlip i.1 i.2 ω ∈ C}) := by
  have hlim : Tendsto zeroWindingProbability atTop (𝓝 H.law) := by
    simpa only [commonLimitCertificate_law] using zeroWindingProbability_tendsto H U
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_goodSeeds_finite_and_nativeFlip_mem s i hCfin)

/-- Complements of generating finite height cylinders are again generating
finite height cylinders. -/
theorem compl_mem_finiteHeightCylinders {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) : Cᶜ ∈ finiteHeightCylinders := by
  rcases hCfin with ⟨D, hD, rfl⟩
  exact ⟨Dᶜ, compl_mem_measurableCylinders hD, Set.preimage_compl⟩

/-- If two open sets partition an open-carrier property `G`, the first has
no topological frontier on `G`. The carrier itself need not be closed. -/
theorem frontier_subset_compl_of_open_partition {G D E : Set Environment}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : Disjoint D E)
    (hcover : G ⊆ D ∪ E) : frontier D ⊆ Gᶜ := by
  intro x hxfront hxG
  rcases hcover hxG with hxD | hxE
  · have hx : x ∈ D ∩ frontier D := ⟨hxD, hxfront⟩
    rwa [hD.inter_frontier_eq] at hx
  · exact (Set.disjoint_left.mp (Disjoint.frontier_left hE hDE) hxfront) hxE

/-- With the native crossing/radius input, every restricted nonidentity
native-flip stratum has null frontier on the accepted common-limit law. -/
theorem commonLimit_frontier_goodSeeds_finite_nativeFlip_null
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    (H.law : Measure Environment) (frontier {ω : Environment | GoodSeeds s ω ∧
      FiniteComponentAt i.1 ω ∧ boundedComponentFlip i.1 i.2 ω ∈ C}) = 0 := by
  let D : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
    boundedComponentFlip i.1 i.2 ω ∈ C}
  let E : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
    boundedComponentFlip i.1 i.2 ω ∈ Cᶜ}
  let G : Set Environment := {ω | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω}
  have hDE : Disjoint D E := by
    apply Set.disjoint_left.mpr
    intro ω hωD hωE
    exact hωE.2.2 hωD.2.2
  have hcover : G ⊆ D ∪ E := by
    intro ω hω
    by_cases hmem : boundedComponentFlip i.1 i.2 ω ∈ C
    · exact Or.inl ⟨hω.1, hω.2, hmem⟩
    · exact Or.inr ⟨hω.1, hω.2, hmem⟩
  have hsub : frontier D ⊆ Gᶜ := frontier_subset_compl_of_open_partition
    (isOpen_goodSeeds_finite_and_nativeFlip_mem s i hCfin)
    (isOpen_goodSeeds_finite_and_nativeFlip_mem s i
      (compl_mem_finiteHeightCylinders hCfin)) hDE hcover
  change (H.law : Measure Environment) (frontier D) = 0
  apply measure_mono_null hsub
  have hlaw : (commonLimitCertificate H U).balancedPlaneLimit.law = H.law := rfl
  have hfin : ∀ j : OddFaceIndex, ∀ᵐ ω ∂(H.law : Measure Environment),
      FiniteComponentAt j.1 ω := by
    intro j
    simpa only [E1.BalancedPlaneLimit.model_pi, hlaw] using
      actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model A hradius j
  have hgood : ∀ᵐ ω ∂(H.law : Measure Environment), GoodSeeds s ω := by
    have h := ae_goodSeeds (commonLimitCertificate H U).balancedPlaneLimit.model
      (actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model A hradius) s
    simpa only [E1.BalancedPlaneLimit.model_pi, hlaw] using h
  rw [show Gᶜ = {ω | ¬(GoodSeeds s ω ∧ FiniteComponentAt i.1 ω)} by rfl]
  rw [← ae_iff]
  exact hgood.and (hfin i)

/-- Exact torus-mass convergence for the nonidentity restricted native-flip
stratum. The input is only the accepted common limit and native radius law;
no finite-volume native-flip invariance is assumed or concluded. -/
theorem commonLimit_tendsto_goodSeeds_finite_nativeFlip_measure
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hradius : ActualRadiusCircuitInterface
      (commonLimitCertificate H U).balancedPlaneLimit.model A)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) {C : Set Environment}
    (hCfin : C ∈ finiteHeightCylinders) :
    Tendsto (fun k => (zeroWindingProbability k : Measure Environment)
      {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
        boundedComponentFlip i.1 i.2 ω ∈ C}) atTop
      (𝓝 ((H.law : Measure Environment) {ω : Environment | GoodSeeds s ω ∧
        FiniteComponentAt i.1 ω ∧ boundedComponentFlip i.1 i.2 ω ∈ C})) := by
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (zeroWindingProbability_tendsto H U)
    (commonLimit_frontier_goodSeeds_finite_nativeFlip_null
      H U A hradius s i hCfin)

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
