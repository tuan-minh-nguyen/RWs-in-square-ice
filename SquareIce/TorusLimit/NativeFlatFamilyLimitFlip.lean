/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.FiniteComponentFlipDLR
import SquareIce.TorusLimit.FlatFamilyRemoteSigns
import SquareIce.TorusLimit.HeightCylinderIdentification

/-!
# Local native component flips through flat-family torus limits

On a sector on which a marked component is a flat singleton, the native
full-plane flip changes only the marked face.  The period-residue flip instead
changes every translate of that face.  Once a fixed finite height window
contains no other representative of the marked residue class, the two actions
therefore have exactly the same restriction to that window.

This file turns that elementary observation into a measure-transport theorem.
The native flip is continuous on every flat-singleton sector.  Exact finite
counting transport and fixed-clopen weak convergence show that its pushforward
of any zero-winding weak-cluster law restricted to a full flat-family sector is
the same restricted law.  This is not invariance of any fixed torus lift law:
the already proved flat-odd counterexample is entirely compatible with the
finite-window identification below.  Nor is the explicit flat-family sector
asserted to be the intended full-plane Gibbs law, or to have positive mass at
an arbitrary cluster.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeFlatFamilyLimitFlip

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open FiniteComponentFlipDLR

noncomputable section

open Classical

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Native flips are local on a flat-singleton sector -/

/-- Any sector in which `seed` is a flat star has a continuous native-flip
restriction.  No global continuity or measurability of the native flip on
infinite or arbitrarily large components is asserted. -/
theorem continuous_nativeFlip_on_flatStarSector
    {seed : Lattice} (hseed : OddFace seed) (S : Set Environment)
    (hstar : ∀ ω ∈ S, FlatStarAt (normalizedHeight ω) seed) :
    Continuous (fun ω : S => boundedComponentFlip seed hseed ω.1) := by
  have hheight (z : Lattice) : Continuous (fun ω : S =>
      normalizedHeight (boundedComponentFlip seed hseed ω.1) z) := by
    have heq (ω : S) :
        normalizedHeight (boundedComponentFlip seed hseed ω.1) z =
          if z = seed then -normalizedHeight ω.1 z else normalizedHeight ω.1 z :=
      normalizedHeight_boundedComponentFlip_flatStar_apply hseed (hstar ω.1 ω.2) z
    simp_rw [heq]
    by_cases hz : z = seed
    · subst z
      simp only [ite_true]
      have hbase : Continuous (fun ω : S => normalizedHeight ω.1 seed) :=
        (continuous_normalizedHeight_int seed).comp continuous_subtype_val
      exact hbase.neg
    · simp only [hz, if_false]
      exact (continuous_normalizedHeight_int z).comp continuous_subtype_val
  refine isInducing_bitField.continuous_iff.mpr ?_
  apply continuous_pi
  rintro ⟨a, x⟩
  simp only [Function.comp_apply, bitField]
  fin_cases a
  · have heq : (fun ω : S => bitOfInt
        (arrow 0 (boundedComponentFlip seed hseed ω.1) x)) =
        (fun ω : S => bitOfInt
          (normalizedHeight (boundedComponentFlip seed hseed ω.1) x -
            normalizedHeight (boundedComponentFlip seed hseed ω.1) (x - (0, 1)))) := by
      funext ω
      exact congrArg bitOfInt (normalizedHeight_rep _ x).1
    change Continuous (fun ω : S => bitOfInt
      (arrow 0 (boundedComponentFlip seed hseed ω.1) x))
    rw [heq]
    exact (continuous_of_discreteTopology (f := bitOfInt)).comp
      ((hheight x).sub (hheight (x - (0, 1))))
  · have heq : (fun ω : S => bitOfInt
        (arrow 1 (boundedComponentFlip seed hseed ω.1) x)) =
        (fun ω : S => bitOfInt
          (normalizedHeight (boundedComponentFlip seed hseed ω.1) (x - (1, 0)) -
            normalizedHeight (boundedComponentFlip seed hseed ω.1) x)) := by
      funext ω
      exact congrArg bitOfInt (normalizedHeight_rep _ x).2
    change Continuous (fun ω : S => bitOfInt
      (arrow 1 (boundedComponentFlip seed hseed ω.1) x))
    rw [heq]
    exact (continuous_of_discreteTopology (f := bitOfInt)).comp
      ((hheight (x - (1, 0))).sub (hheight x))

/-- The corresponding measurable restriction, with the actual cylinder sigma
algebra on both the subtype and the target. -/
theorem measurable_nativeFlip_on_flatStarSector
    {seed : Lattice} (hseed : OddFace seed) (S : Set Environment)
    (hstar : ∀ ω ∈ S, FlatStarAt (normalizedHeight ω) seed) :
    Measurable (fun ω : S => boundedComponentFlip seed hseed ω.1) :=
  (continuous_nativeFlip_on_flatStarSector hseed S hstar).measurable

/-- On a clopen flat-star sector, the native-flip preimage of a clopen event is
again clopen after intersection with that sector. -/
theorem isClopen_nativeFlip_preimage_inter
    {seed : Lattice} (hseed : OddFace seed) {S C : Set Environment}
    (hS : IsClopen S) (hC : IsClopen C)
    (hstar : ∀ ω ∈ S, FlatStarAt (normalizedHeight ω) seed) :
    IsClopen (boundedComponentFlip seed hseed ⁻¹' C ∩ S) := by
  let f : S → Environment := fun ω => boundedComponentFlip seed hseed ω.1
  have hf : Continuous f := continuous_nativeFlip_on_flatStarSector hseed S hstar
  have hpre : IsClopen (f ⁻¹' C) := hC.preimage hf
  have himage : Subtype.val '' (f ⁻¹' C) =
      boundedComponentFlip seed hseed ⁻¹' C ∩ S := by
    ext η
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨hω, ω.2⟩
    · rintro ⟨hηC, hηS⟩
      exact ⟨⟨η, hηS⟩, hηC, rfl⟩
  rw [← himage]
  exact ⟨hS.1.isClosedMap_subtype_val _ hpre.1,
    hS.2.isOpenMap_subtype_val _ hpre.2⟩

/-- Measurability variant used for the final all-measurable-set law equality. -/
theorem measurableSet_nativeFlip_preimage_inter
    {seed : Lattice} (hseed : OddFace seed) {S C : Set Environment}
    (hS : MeasurableSet S) (hC : MeasurableSet C)
    (hstar : ∀ ω ∈ S, FlatStarAt (normalizedHeight ω) seed) :
    MeasurableSet (boundedComponentFlip seed hseed ⁻¹' C ∩ S) := by
  let f : S → Environment := fun ω => boundedComponentFlip seed hseed ω.1
  have hf : Measurable f := measurable_nativeFlip_on_flatStarSector hseed S hstar
  have hpre : MeasurableSet (f ⁻¹' C) := hC.preimage hf
  have himage : Subtype.val '' (f ⁻¹' C) =
      boundedComponentFlip seed hseed ⁻¹' C ∩ S := by
    ext η
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨hω, ω.2⟩
    · rintro ⟨hηC, hηS⟩
      exact ⟨⟨η, hηS⟩, hηC, rfl⟩
  rw [← himage]
  exact hS.subtype_image hpre

/-! ### Exact finite-window period/native dictionary -/

/-- If `J` contains only the central representative of the flipped residue
class, the actual period-residue flip and the native one-component flip have
identical normalized heights on `J`. -/
theorem normalizedHeight_periodFlip_eq_nativeFlip_on
    {n : ℕ} [NeZero n] {J : Finset Lattice} (seeds : ι → Lattice) (i : ι)
    (hseed : OddFace (seeds i))
    (hunique : ∀ z ∈ J, vertexMod n z = vertexMod n (seeds i) → z = seeds i)
    (ω : FlatFamilyEnvironment n seeds) (z : Lattice) (hzJ : z ∈ J) :
    normalizedHeight (periodicLift (flipFamily n seeds i ω).1.1) z =
      normalizedHeight (boundedComponentFlip (seeds i) hseed
        (periodicLift ω.1.1)) z := by
  have hs : FlatStarAt (normalizedHeight (periodicLift ω.1.1)) (seeds i) := by
    rw [normalizedHeight_periodicLift_eq_zeroWindingHeight]
    exact ω.2.1 i
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipFamily, negateAtOfFlatStar_apply,
    normalizedHeight_boundedComponentFlip_flatStar_apply hseed hs]
  by_cases hz : z = seeds i
  · subst z
    simp [negateResidue]
  · have hv : vertexMod n z ≠ vertexMod n (seeds i) := by
      intro heq
      exact hz (hunique z hzJ heq)
    simp [negateResidue, hz, hv]

/-- A fixed window eventually contains only one representative of a fixed
period residue class.  This is a proof-mechanical form of the same eventual
statement used in the height dictionary. -/
private lemma eventually_unique_residue_on
    (J : Finset Lattice) (seed : Lattice) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ J,
      vertexMod (2 * (φ k + 1)) z = vertexMod (2 * (φ k + 1)) seed → z = seed := by
  apply (J.eventually_all).2
  intro z hz
  by_cases hzs : z = seed
  · filter_upwards [] with k
    intro _heq
    exact hzs
  · filter_upwards [hφ.eventually (eventually_vertexMod_ne z seed hzs)] with k hk heq
    exact absurd heq hk

/-- Along any cofinal sequence of positive even periods, every fixed finite
height window eventually has the uniqueness property needed by the preceding
exact dictionary. -/
theorem eventually_normalizedHeight_periodFlip_eq_nativeFlip_on
    (J : Finset Lattice) (seeds : ι → Lattice) (i : ι)
    (hseed : OddFace (seeds i)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k : ℕ in atTop, ∀ ω : FlatFamilyEnvironment (2 * (φ k + 1)) seeds,
      ∀ z ∈ J, normalizedHeight (periodicLift (flipFamily (2 * (φ k + 1)) seeds i ω).1.1) z =
        normalizedHeight (boundedComponentFlip (seeds i) hseed
          (periodicLift ω.1.1)) z := by
  have hev := eventually_unique_residue_on J (seeds i) hφ
  filter_upwards [hev] with k hk
  intro ω z hzJ
  exact normalizedHeight_periodFlip_eq_nativeFlip_on (J := J) seeds i hseed
    (fun z hzJ heq => hk z hzJ heq) ω z hzJ

/-! ### Exact finite counting and measure transport -/

/-- The period flip gives an involutive equivalence between the native-flip
preimage fibre and the original fibre of every height-local event. -/
theorem sum_zeroWinding_nativeFlip_preimage_flatFamily
    {n : ℕ} [NeZero n] (J : Finset Lattice) (C : Set Environment)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice) (i : ι) (hseed : OddFace (seeds i))
    (hunique : ∀ z ∈ J, vertexMod n z = vertexMod n (seeds i) → z = seeds i) :
    (∑ ω : ZeroWindingEnvironment n,
      if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
        boundedComponentFlip (seeds i) hseed (periodicLift ω.1) ∈ C then (1 : ℝ) else 0) =
      ∑ ω : ZeroWindingEnvironment n,
        if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0 := by
  let P : ZeroWindingEnvironment n → Prop := fun ω =>
    FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds
  let QN : ZeroWindingEnvironment n → Prop := fun ω =>
    boundedComponentFlip (seeds i) hseed (periodicLift ω.1) ∈ C
  let QO : ZeroWindingEnvironment n → Prop := fun ω => periodicLift ω.1 ∈ C
  have hmem (ω : FlatFamilyEnvironment n seeds) :
      QO (flipFamily n seeds i ω).1 ↔ QN ω.1 := by
    exact hlocal _ _ (fun z hz =>
      normalizedHeight_periodFlip_eq_nativeFlip_on (J := J) seeds i hseed hunique ω z hz)
  let e := flatFamilyFlipEquiv n seeds i
  let ef : {ω : FlatFamilyEnvironment n seeds // QN ω.1} ≃
      {ω : FlatFamilyEnvironment n seeds // QO ω.1} :=
    Equiv.subtypeEquiv e (fun ω => (hmem ω).symm)
  let eall : {ω : ZeroWindingEnvironment n // P ω ∧ QN ω} ≃
      {ω : ZeroWindingEnvironment n // P ω ∧ QO ω} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter P QN).symm.trans
      (ef.trans (Equiv.subtypeSubtypeEquivSubtypeInter P QO))
  change (∑ ω : ZeroWindingEnvironment n, if P ω ∧ QN ω then (1 : ℝ) else 0) =
    ∑ ω : ZeroWindingEnvironment n, if P ω ∧ QO ω then (1 : ℝ) else 0
  rw [sum_ite_one_eq_card_subtype, sum_ite_one_eq_card_subtype]
  exact congrArg (fun k : ℕ => (k : ℝ)) (Fintype.card_congr eall)

/-- Exact finite-volume native-preimage transport on the actual flat-family
sector, for every event determined by the heights on a residue-uniqueness
window. -/
theorem measureReal_zeroWinding_nativeFlip_preimage_inter
    {n : ℕ} [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (J : Finset Lattice) {C : Set Environment} (hC : IsClopen C)
    (hlocal : ∀ ω η, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (seeds : ι → Lattice) (i : ι) (hseed : OddFace (seeds i))
    (hunique : ∀ z ∈ J, vertexMod n z = vertexMod n (seeds i) → z = seeds i) :
    (zeroWindingFiniteVolumeMeasure n).real
        (boundedComponentFlip (seeds i) hseed ⁻¹' C ∩ FiniteFlatFamilyEvent n seeds) =
      (zeroWindingFiniteVolumeMeasure n).real (C ∩ FiniteFlatFamilyEvent n seeds) := by
  let S := FiniteFlatFamilyEvent n seeds
  let G := boundedComponentFlip (seeds i) hseed ⁻¹' C ∩ S
  let D := C ∩ S
  have hS : IsClopen S := isClopen_finiteFlatFamilyEvent n seeds
  have hstar : ∀ ω ∈ S, FlatStarAt (normalizedHeight ω) (seeds i) := by
    intro ω hω
    exact hω.1 i
  have hG : IsClopen G := isClopen_nativeFlip_preimage_inter hseed hS hC hstar
  have hD : IsClopen D := hC.inter hS
  let fG := BoundedContinuousFunction.indicator G hG
  let fD := BoundedContinuousFunction.indicator D hD
  have hfG (ω : ZeroWindingEnvironment n) :
      fG (periodicLift ω.1) =
        if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
          boundedComponentFlip (seeds i) hseed (periodicLift ω.1) ∈ C then (1 : ℝ) else 0 := by
    simp [fG, G, S, Set.indicator, FiniteFlatFamilyEvent,
      normalizedHeight_periodicLift_eq_zeroWindingHeight, and_comm]
  have hfD (ω : ZeroWindingEnvironment n) :
      fD (periodicLift ω.1) =
        if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds ∧
          periodicLift ω.1 ∈ C then (1 : ℝ) else 0 := by
    simp [fD, D, S, Set.indicator, FiniteFlatFamilyEvent,
      normalizedHeight_periodicLift_eq_zeroWindingHeight, and_comm]
  have hi : (∫ ω, fG ω ∂zeroWindingFiniteVolumeMeasure n) =
      ∫ ω, fD ω ∂zeroWindingFiniteVolumeMeasure n := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average n fG fG.continuous.measurable,
      integral_zeroWindingFiniteVolumeMeasure_eq_average n fD fD.continuous.measurable]
    simp_rw [hfG, hfD]
    rw [sum_zeroWinding_nativeFlip_preimage_flatFamily J C hlocal seeds i hseed hunique]
  simpa only [fG, fD, BoundedContinuousFunction.indicator_apply,
    integral_indicator_one hG.1.measurableSet, integral_indicator_one hD.1.measurableSet,
    G, D, S] using hi

/-! ### Weak-cluster transport on the full flat-family sector -/

/-- Every generating finite height cylinder has a finite set of height
coordinates which determines membership. -/
theorem exists_support_of_mem_finiteHeightCylinders {C : Set Environment}
    (hC : C ∈ finiteHeightCylinders) :
    ∃ J : Finset Lattice, ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C) := by
  rcases hC with ⟨D, hD, rfl⟩
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders D).mp hD
  refine ⟨J, ?_⟩
  intro ω η h
  change J.restrict (normalizedHeightField η) ∈ S ↔
    J.restrict (normalizedHeightField ω) ∈ S
  have heq : J.restrict (normalizedHeightField η) = J.restrict (normalizedHeightField ω) := by
    funext z
    exact h z.1 z.2
  rw [heq]

/-- Native-flip preimage masses and original masses agree on every fixed
finite height cylinder intersected with the full flat-family sector of an
actual zero-winding weak cluster. -/
theorem measureReal_nativeFlip_preimage_inter_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders) :
    (π : Measure Environment).real
        (boundedComponentFlip (seeds i) hseed ⁻¹' C ∩ FlatFamilyEvent seeds) =
      (π : Measure Environment).real (C ∩ FlatFamilyEvent seeds) := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  let F := FlatFamilyEvent seeds
  let G := boundedComponentFlip (seeds i) hseed ⁻¹' C ∩ F
  let D := C ∩ F
  have hC : IsClopen C := isClopen_of_mem_finiteHeightCylinders hCfin
  have hF : IsClopen F := isClopen_flatFamilyEvent seeds
  have hstar : ∀ ω ∈ F, FlatStarAt (normalizedHeight ω) (seeds i) := by
    intro ω hω
    exact hω i
  have hG : IsClopen G := isClopen_nativeFlip_preimage_inter hseed hF hC hstar
  have hD : IsClopen D := hC.inter hF
  have hweakG := FlatStar.tendsto_measureReal_of_isClopen hlim hG
  have hweakD := FlatStar.tendsto_measureReal_of_isClopen hlim hD
  have hunique := eventually_unique_residue_on J (seeds i) hφ
  have hsep := eventually_flatFamily_residueSeparation seeds hinj hφ
  have heq : (fun k => ((zeroWindingProbability (φ k) : ProbabilityMeasure Environment) :
      Measure Environment).real G) =ᶠ[atTop]
      (fun k => ((zeroWindingProbability (φ k) : ProbabilityMeasure Environment) :
        Measure Environment).real D) := by
    filter_upwards [hunique, hsep] with k hk hks
    rw [show G = boundedComponentFlip (seeds i) hseed ⁻¹' C ∩
        FiniteFlatFamilyEvent (2 * (φ k + 1)) seeds by
      rw [finiteFlatFamilyEvent_eq_full_of_separated (2 * (φ k + 1)) seeds hks],
      show D = C ∩ FiniteFlatFamilyEvent (2 * (φ k + 1)) seeds by
        rw [finiteFlatFamilyEvent_eq_full_of_separated (2 * (φ k + 1)) seeds hks]]
    exact measureReal_zeroWinding_nativeFlip_preimage_inter J hC hlocal seeds i hseed hk
  exact tendsto_nhds_unique (hweakG.congr' heq) hweakD

/-- **Restricted native-flip law at a zero-winding weak cluster.**  Pull the
cluster law back to the actual full flat-family subtype, push it forward by
the literal native bounded-component flip, and the result is exactly the
cluster law restricted to that sector.  No global measurability assertion for
the native flip is needed: its restriction to this subtype is continuous. -/
theorem map_nativeFlip_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i)) :
    Measure.map
        (fun ω : FlatFamilyEvent seeds => boundedComponentFlip (seeds i) hseed ω.1)
        (Measure.comap (Subtype.val : FlatFamilyEvent seeds → Environment)
          (π : Measure Environment)) =
      (π : Measure Environment).restrict (FlatFamilyEvent seeds) := by
  let F := FlatFamilyEvent seeds
  let f : F → Environment := fun ω => boundedComponentFlip (seeds i) hseed ω.1
  let μ := Measure.comap (Subtype.val : F → Environment) (π : Measure Environment)
  change Measure.map f μ = (π : Measure Environment).restrict F
  have hFmeas : MeasurableSet F := (isClopen_flatFamilyEvent seeds).1.measurableSet
  have hstar : ∀ ω ∈ F, FlatStarAt (normalizedHeight ω) (seeds i) := by
    intro ω hω
    exact hω i
  have hf : Measurable f := measurable_nativeFlip_on_flatStarSector hseed F hstar
  have himage (C : Set Environment) : Subtype.val '' (f ⁻¹' C) =
      boundedComponentFlip (seeds i) hseed ⁻¹' C ∩ F := by
    ext η
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨hω, ω.2⟩
    · rintro ⟨hηC, hηF⟩
      exact ⟨⟨η, hηF⟩, hηC, rfl⟩
  apply MeasureTheory.ext_of_generate_finite finiteHeightCylinders
    generateFrom_finiteHeightCylinders isPiSystem_finiteHeightCylinders
  · intro C hCfin
    have hCm : MeasurableSet C := (isClopen_of_mem_finiteHeightCylinders hCfin).1.measurableSet
    have hpre : MeasurableSet (f ⁻¹' C) := hCm.preimage hf
    rw [Measure.map_apply hf hCm, Measure.restrict_apply hCm,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => hFmeas.subtype_image hs) _ hpre, himage]
    exact (measureReal_eq_measureReal_iff).mp
      (measureReal_nativeFlip_preimage_inter_flatFamily_of_zeroWinding_cluster
        hφ hlim seeds hinj i hseed hCfin)
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => hFmeas.subtype_image hs) _ MeasurableSet.univ]
    simp [F]

/-- The normalized conditional form, stated only when the flat-family sector
has strictly positive mass.  Both measures are then probability measures; the
target is the library's literal `ProbabilityTheory.cond`. -/
theorem measurePreserving_nativeFlip_flatFamily_cond_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (hpos : 0 < (π : Measure Environment).real (FlatFamilyEvent seeds)) :
    MeasurePreserving
        (fun ω : FlatFamilyEvent seeds => boundedComponentFlip (seeds i) hseed ω.1)
        (((π : Measure Environment) (FlatFamilyEvent seeds))⁻¹ •
          Measure.comap (Subtype.val : FlatFamilyEvent seeds → Environment)
            (π : Measure Environment))
        ((π : Measure Environment)[|FlatFamilyEvent seeds]) := by
  let F := FlatFamilyEvent seeds
  let f : F → Environment := fun ω => boundedComponentFlip (seeds i) hseed ω.1
  have hstar : ∀ ω ∈ F, FlatStarAt (normalizedHeight ω) (seeds i) := by
    intro ω hω
    exact hω i
  have hf : Measurable f := measurable_nativeFlip_on_flatStarSector hseed F hstar
  have hFne : (π : Measure Environment) F ≠ 0 := by
    intro hzero
    have hp := hpos
    rw [Measure.real_def, show FlatFamilyEvent seeds = F from rfl, hzero] at hp
    simp at hp
  have hFmeas : MeasurableSet F := (isClopen_flatFamilyEvent seeds).1.measurableSet
  have hsource : IsProbabilityMeasure (((π : Measure Environment) F)⁻¹ •
      Measure.comap (Subtype.val : F → Environment) (π : Measure Environment)) := by
    constructor
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs => hFmeas.subtype_image hs) _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe]
    exact ENNReal.inv_mul_cancel hFne (measure_ne_top _ _)
  letI : IsProbabilityMeasure (((π : Measure Environment) F)⁻¹ •
      Measure.comap (Subtype.val : F → Environment) (π : Measure Environment)) := hsource
  letI : IsProbabilityMeasure ((π : Measure Environment)[|F]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hFne
  refine ⟨hf, ?_⟩
  change Measure.map f (((π : Measure Environment) F)⁻¹ •
    Measure.comap (Subtype.val : F → Environment) (π : Measure Environment)) = _
  rw [Measure.map_smul, map_nativeFlip_flatFamily_of_zeroWinding_cluster
    hφ hlim seeds hinj i hseed]
  rfl

end

end SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
