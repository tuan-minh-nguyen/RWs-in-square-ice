/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawComponentIntegratedComparison
import SquareIce.Components.ActualNormalizedArbitraryBandMomentsClient
import SquareIce.Components.ActualFullPlaneComponentStatisticsClient
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourierClient
import SquareIce.TorusLimit.WiredAlternatingArm

/-!
# Positive-level raw/normalized moment client

The actual four-torus defect has four odd marks in one physical component.
Its component is contained in the centred face box of radius two, trapping
its full dual fill in the same box and bounding its dual radius by sixteen.
It has radius at least three. Hence it is active at native dyadic level two,
three, or four according to its actual radius; no exact radius is assumed.

On the complete four-mark cylinder all marks inherit this activity. There is
one physical sign coordinate, the normalized component amplitude is nonzero,
and the raw conditional second moment is exactly sixteen times the normalized
one. This is a positive-level finite-environment counterexample to raw versus
normalized second-moment identification, not merely a summand calculation or
a cutoff-zero restatement.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RawComponentConditionalMoments.Client

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open RawComponentConditionalMoments
open SquareIce.TorusLimit
open SquareIce.FiniteOrbitExample
open SquareIce.Environment SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open ActualNormalizedArbitraryBandMoments
open CompatibleO1.UnsignedCovariance
open InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client

noncomputable section

/-- The complete four-mark physical component on the explicit sample. -/
noncomputable def defectMarks : Finset OddFaceIndex :=
  SaturatedActualPhase.componentSeeds odd_seed (component_finite_sampleEnv (0 : Vertex 4))

lemma mem_defectMarks_iff {i : OddFaceIndex} :
    i ∈ defectMarks ↔ i.1 ∈ complementComponent
      (normalizedHeight (sampleEnv (0 : Vertex 4))) seed := by
  exact SaturatedActualPhase.mem_componentSeeds odd_seed
    (component_finite_sampleEnv (0 : Vertex 4)) i

/-- The full four-mark cylinder is finite-component good. -/
theorem goodSeeds_defectMarks : GoodSeeds defectMarks (sampleEnv (0 : Vertex 4)) := by
  intro i hi
  have hmem := mem_defectMarks_iff.mp hi
  change (complementComponent (normalizedHeight (sampleEnv (0 : Vertex 4))) i.1).Finite
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hmem]
  exact component_finite_sampleEnv (0 : Vertex 4)

/-- Every mark has exactly four marked representatives. -/
theorem defectMarks_card : defectMarks.card = 4 := by
  change (SaturatedActualPhase.componentSeeds odd_seed
    (component_finite_sampleEnv (0 : Vertex 4))).card = 4
  rw [componentSeeds_card_eq_componentMultiplicity odd_seed
    (component_finite_sampleEnv (0 : Vertex 4))]
  exact SquareIce.TorusLimit.defect_sample_componentMultiplicity_eq_four

lemma componentSeeds_eq_of_mem {h : Lattice → ℤ} {seed₀ v : Lattice}
    (hseed : OddFace seed₀) (hv : OddFace v)
    (hmem : v ∈ complementComponent h seed₀)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed₀).Finite) :
    SaturatedActualPhase.componentSeeds hv hCv =
      SaturatedActualPhase.componentSeeds hseed hCs := by
  apply Finset.ext
  intro j
  rw [SaturatedActualPhase.mem_componentSeeds,
    SaturatedActualPhase.mem_componentSeeds]
  rw [SaturatedActualPhase.complementComponent_eq_of_mem hmem]

/-- Every mark of the complete defect cylinder indexes that same physical
component, with no independent marked-sign coordinates. -/
theorem physicalComponent_defectMarks (i : defectMarks) :
    physicalComponent goodSeeds_defectMarks i = defectMarks := by
  exact componentSeeds_eq_of_mem odd_seed i.1.2 (mem_defectMarks_iff.mp i.2)
    (goodSeeds_defectMarks i.1 i.2) (component_finite_sampleEnv (0 : Vertex 4))

/-- The varying physical-component partition is exactly one class. -/
theorem physicalComponents_defectMarks :
    physicalComponents defectMarks goodSeeds_defectMarks = {defectMarks} := by
  classical
  apply Finset.ext
  intro c
  constructor
  · intro hc
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hc
    simp [physicalComponent_defectMarks]
  · intro hc
    have hc' : c = defectMarks := by simpa using hc
    subst c
    let i : defectMarks := ⟨goodUnsignedIndex, mem_defectMarks_iff.mpr
      (seed_mem_complementComponent _ _)⟩
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_attach _ _, physicalComponent_defectMarks i⟩

/-- The canonical nonzero potential of the marked defect component. -/
theorem defect_componentPotential_seed_ne_zero :
    componentPotential (normalizedHeight (sampleEnv (0 : Vertex 4))) seed
      (component_finite_sampleEnv (0 : Vertex 4)) seed ≠ 0 := by
  obtain ⟨_hC, hp, _hl, _hu⟩ := goodDefectSample_radiusActiveBetween
  exact hp

/-- The finite component is trapped in the radius-two centred box. -/
lemma defect_component_subset_centeredBox :
    complementComponent (normalizedHeight (sampleEnv (0 : Vertex 4))) seed ⊆
      centeredFaceBox seed 2 := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder
    sampleEnv_zero_mem_defectCylinder]
  intro z hz
  change z ∈ centeredFaceBox seed 2
  simp +decide [envelope] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    rw [mem_centeredFaceBox] <;> norm_num [seed]

/-- The literal full-fill radius is at most sixteen. -/
theorem defectUpperRadius_le_sixteen : defectUpperRadius ≤ 16 := by
  let hC := component_finite_sampleEnv (0 : Vertex 4)
  have hfill := planeFill_subset_closedBall_of_complement_subset hC
    defect_component_subset_centeredBox
  have hfill' : planeFill (normalizedHeight (sampleEnv (0 : Vertex 4))) seed hC ⊆
      Metric.closedBall (integerToPlane seed) ((16 : ℝ) / 8) := by
    norm_num
    exact hfill
  exact dualRadius_le_of_planeFill_subset_closedBall hC (by norm_num) hfill'

/-- The selected native level is genuinely positive and depends on the actual
radius, not on an assumption that it is singleton or has a fixed value. -/
noncomputable def defectPositiveLevel : ℕ :=
  if defectUpperRadius ≤ 4 then 2 else if defectUpperRadius ≤ 8 then 3 else 4

/-- The actual four-point component is active at a positive native dyadic
level. The three branches are `(2,4]`, `(4,8]`, and `(8,16]`. -/
theorem defectPositiveLevel_seedRadiusActive :
    RadiusActiveAt (dyadicScale defectPositiveLevel) goodUnsignedIndex seed
      (sampleEnv (0 : Vertex 4)) := by
  let hC := component_finite_sampleEnv (0 : Vertex 4)
  have hthree : 3 ≤ defectUpperRadius := by
    exact three_le_dualRadius_sampleEnv_of_nonSingleton (Or.inl rfl)
  have hb : dyadicScale defectPositiveLevel < defectUpperRadius ∧
      defectUpperRadius ≤ 2 * dyadicScale defectPositiveLevel := by
    unfold defectPositiveLevel
    split_ifs with h4 h8
    · norm_num [dyadicScale]
      constructor <;> linarith
    · norm_num [dyadicScale]
      constructor <;> linarith
    · norm_num [dyadicScale]
      constructor <;> linarith [defectUpperRadius_le_sixteen]
  exact ⟨hC, defect_componentPotential_seed_ne_zero, hb.1, hb.2⟩

/-- The selected level is not cutoff zero (and is at least two). -/
theorem two_le_defectPositiveLevel : 2 ≤ defectPositiveLevel := by
  unfold defectPositiveLevel
  split_ifs <;> norm_num

/-- The active native predicate at the selected positive level. -/
theorem defectPositiveLevel_seedNativeActive :
    (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel).IsActiveAt goodUnsignedIndex seed
        (sampleEnv (0 : Vertex 4)) :=
  defectPositiveLevel_seedRadiusActive

/-- Activity is independent of the odd representative of a physical
component. -/
lemma radiusActiveAt_of_mem {ω : Environment} {seed₀ v : Lattice}
    (hseed : OddFace seed₀) {t : ℝ} {x : Lattice}
    (ha : RadiusActiveAt t ⟨seed₀, hseed⟩ x ω)
    (hmem : v ∈ complementComponent (normalizedHeight ω) seed₀) :
    RadiusActiveAt t (SaturatedActualPhase.oddIndexOfMem hseed hmem) x ω := by
  rw [← ActualNormalizedSourceEnergy.rootedActive_iff_radiusActiveAt] at ha ⊢
  exact (rootedActive_of_complementComponent_eq
    (SaturatedActualPhase.complementComponent_eq_of_mem hmem) x t (2 * t)).mp ha

/-- Every one of the four marks inherits activity at the same positive native
level. -/
theorem radiusActive_defectMarks (i : defectMarks) :
    RadiusActiveAt (dyadicScale defectPositiveLevel) i.1 seed
      (sampleEnv (0 : Vertex 4)) := by
  have hmem := mem_defectMarks_iff.mp i.2
  have ha := radiusActiveAt_of_mem odd_seed defectPositiveLevel_seedRadiusActive hmem
  have hid : SaturatedActualPhase.oddIndexOfMem odd_seed hmem = i.1 := Subtype.ext rfl
  rw [← hid]
  exact ha

/-- The canonical physical sign coordinate. -/
noncomputable def defectComponentIndex : physicalComponents defectMarks goodSeeds_defectMarks :=
  componentIndex goodSeeds_defectMarks
    ⟨goodUnsignedIndex, mem_defectMarks_iff.mpr (seed_mem_complementComponent _ _)⟩

lemma defectComponentIndex_eq (c : physicalComponents defectMarks goodSeeds_defectMarks) :
    c = defectComponentIndex := by
  apply Subtype.ext
  have hc' : c.1 = defectMarks := Finset.mem_singleton.mp
    ((Finset.ext_iff.mp physicalComponents_defectMarks c.1).mp c.2)
  change c.1 = physicalComponent goodSeeds_defectMarks
    ⟨goodUnsignedIndex, mem_defectMarks_iff.mpr (seed_mem_complementComponent _ _)⟩
  rw [hc', physicalComponent_defectMarks]

lemma componentIndex_eq_defectComponentIndex (i : defectMarks) :
    componentIndex goodSeeds_defectMarks i = defectComponentIndex := by
  apply defectComponentIndex_eq

lemma sum_defectComponents (F : physicalComponents defectMarks goodSeeds_defectMarks → ℝ) :
    (∑ c : physicalComponents defectMarks goodSeeds_defectMarks, F c) =
      F defectComponentIndex := by
  classical
  apply Finset.sum_eq_single defectComponentIndex
  · intro c _hc hne
    exact (hne (defectComponentIndex_eq c)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The multiplicity of the canonical representative is four. -/
theorem multiplicity_defectComponentIndex :
    componentMultiplicity (normalizedHeight (sampleEnv (0 : Vertex 4)))
      (componentRepresentative goodSeeds_defectMarks defectComponentIndex).1.1 = 4 := by
  unfold defectComponentIndex
  have hmem := representative_mem_component goodSeeds_defectMarks
    ⟨goodUnsignedIndex, mem_defectMarks_iff.mpr (seed_mem_complementComponent _ _)⟩
  rw [componentMultiplicity_eq_of_mem hmem]
  exact SquareIce.TorusLimit.defect_sample_componentMultiplicity_eq_four

/-- The normalized physical amplitude is the common unnormalized potential;
the four inverse-fourth terms add coherently before any square. -/
theorem componentAmplitude_defectComponentIndex :
    componentAmplitude (dyadicScale defectPositiveLevel) defectMarks
      goodSeeds_defectMarks defectComponentIndex seed =
    (componentPotentialOrZero (normalizedHeight (sampleEnv (0 : Vertex 4))) seed seed : ℝ) := by
  classical
  calc
    componentAmplitude (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks defectComponentIndex seed =
        ∑ i : defectMarks, markedTerm (dyadicScale defectPositiveLevel) i.1 seed
          (sampleEnv (0 : Vertex 4)) := by
      unfold componentAmplitude
      apply Finset.sum_congr rfl
      intro i _hi
      rw [if_pos (componentIndex_eq_defectComponentIndex i)]
    _ = ∑ _i : defectMarks,
        (1 / 4 : ℝ) * (componentPotentialOrZero
          (normalizedHeight (sampleEnv (0 : Vertex 4))) seed seed : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      have hmem := mem_defectMarks_iff.mp i.2
      have hcomp := SaturatedActualPhase.complementComponent_eq_of_mem hmem
      rw [markedTerm, if_pos (radiusActive_defectMarks i)]
      unfold unsignedNormalizedSummand
      rw [componentMultiplicity_eq_of_mem hmem,
        SquareIce.TorusLimit.defect_sample_componentMultiplicity_eq_four,
        componentPotentialOrZero_eq_of_complementComponent_eq hcomp]
      norm_num
    _ = (componentPotentialOrZero (normalizedHeight (sampleEnv (0 : Vertex 4)))
        seed seed : ℝ) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul, defectMarks_card]

/-- In particular the normalized amplitude is nonzero, so the strict excess
client cannot be vacuous. -/
theorem componentAmplitude_defectComponentIndex_ne_zero :
    componentAmplitude (dyadicScale defectPositiveLevel) defectMarks
      goodSeeds_defectMarks defectComponentIndex seed ≠ 0 := by
  rw [componentAmplitude_defectComponentIndex,
    componentPotentialOrZero_of_finite (component_finite_sampleEnv (0 : Vertex 4))]
  exact_mod_cast defect_componentPotential_seed_ne_zero

/-- **Positive-level strict counterexample.** The complete four-mark native
component has strictly larger raw than normalized conditional second moment. -/
theorem defect_componentMoment_lt_rawComponentMoment :
    componentMoment (dyadicScale defectPositiveLevel) defectMarks
      goodSeeds_defectMarks seed seed <
    rawComponentMoment (dyadicScale defectPositiveLevel) defectMarks
      goodSeeds_defectMarks seed seed := by
  apply componentMoment_lt_rawComponentMoment_self_of_nonunit
  · rw [multiplicity_defectComponentIndex]
    norm_num
  · exact componentAmplitude_defectComponentIndex_ne_zero

/-- **Exact sixteen-to-one response of the complete finite sign average.**
This is a local multiplicity response, not a universal raw/normalized ratio. -/
theorem expect_defect_conditionalRawBand_sq :
    (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
      (conditionalRawBand (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks seed ε) ^ 2) =
      16 * (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalNormalizedBand (dyadicScale defectPositiveLevel) defectMarks
          goodSeeds_defectMarks seed ε) ^ 2) := by
  rw [expect_conditionalRawBand_sq, expect_conditionalNormalizedBand_sq,
    sum_defectComponents, sum_defectComponents,
    rawComponentAmplitude_eq_multiplicity_mul, multiplicity_defectComponentIndex]
  norm_num
  ring

/-- The compatible client bundles positivity of level, activity of every mark,
nonzero normalized amplitude, strict moment excess, and the exact factor. -/
theorem defectPositiveLevel_compatible_client :
    2 ≤ defectPositiveLevel ∧ defectMarks.card = 4 ∧
      (∀ i : defectMarks,
        RadiusActiveAt (dyadicScale defectPositiveLevel) i.1 seed
          (sampleEnv (0 : Vertex 4))) ∧
      componentAmplitude (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks defectComponentIndex seed ≠ 0 ∧
      componentMoment (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks seed seed <
      rawComponentMoment (dyadicScale defectPositiveLevel) defectMarks
        goodSeeds_defectMarks seed seed := by
  exact ⟨two_le_defectPositiveLevel, defectMarks_card, radiusActive_defectMarks,
    componentAmplitude_defectComponentIndex_ne_zero,
    defect_componentMoment_lt_rawComponentMoment⟩

end
end SquareIce.ComponentBandBridge.RawComponentConditionalMoments.Client
