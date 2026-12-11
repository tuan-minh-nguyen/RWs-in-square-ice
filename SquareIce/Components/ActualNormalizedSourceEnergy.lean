import SquareIce.Components.PhysicalComponentConditionalMoments
import SquareIce.TorusLimit.SourceInitialDyadicCell

/-!
# The one-copy normalized dyadic moment is the source dyadic energy

On the common finite-component event, the physical-component quadratic form
of the native saturated band is identified with the rooted, duplicate-free
source energy.  The proof keeps the inverse component multiplicities and the
one-level shift between the two dyadic index conventions.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open CompatibleO1
open SquareIce.TorusLimit

noncomputable section

/-- The two activity predicates are literally the same finite-component
radius condition. -/
lemma rootedActive_iff_radiusActiveAt {ω : Environment} (i : OddFaceIndex)
    (x : Lattice) (t : ℝ) :
    RootedActive (normalizedHeight ω) i.1 x t (2 * t) ↔
      RadiusActiveAt t i x ω := by
  rw [rootedActive_iff]
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    exact ⟨hC, hp, hl, hu⟩
  · rintro ⟨hC, hp, hl, hu⟩
    exact ⟨hC, hp, hl, hu⟩

/-- The candidate box of the saturated native band is the source rooted
candidate box at the band's upper endpoint. -/
lemma image_dyadicCandidates_eq_rooted (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    ((AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x).image
        (fun i : OddFaceIndex => i.1) =
      rootedSeedCandidates x ((2 : ℝ) ^ n) := by
  classical
  ext z
  simp only [Finset.mem_image, AEActualBandData.mem_seedBoxCandidates,
    AEActualBandData.dyadicBand_scale, two_mul_dyadicScale,
    mem_rootedSeedCandidates]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i.2⟩
  · rintro ⟨hz, hodd⟩
    exact ⟨⟨z, hodd⟩, hz, rfl⟩

private def candidateEquiv {s : Finset OddFaceIndex} {r : Finset Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r) : ↥s ≃ ↥r :=
  s.equivToSet |>.trans <|
    (Equiv.Set.image (fun i : OddFaceIndex => i.1) (s : Set OddFaceIndex)
      Subtype.coe_injective) |>.trans <|
      (Equiv.setCongr (by rw [← Finset.coe_image, hs])) |>.trans r.equivToSet.symm

@[simp] private lemma candidateEquiv_apply_val {s : Finset OddFaceIndex}
    {r : Finset Lattice} (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (i : ↥s) : ((candidateEquiv hs i : ↥r) : Lattice) = i.1.1 := rfl

/-- Physical components meeting the marked cylinder are exactly the rooted
quotient classes of its image. -/
private noncomputable def physicalComponentClassEquiv {ω : Environment}
    {s : Finset OddFaceIndex} {r : Finset Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (hgood : GoodSeeds s ω) :
    physicalComponents s hgood ≃
      RootedComponentClass (normalizedHeight ω) r := by
  let e := candidateEquiv hs
  have hgood' (i : ↥s) :
      (complementComponent (normalizedHeight ω) i.1.1).Finite := hgood i.1 i.2
  let G : RootedComponentClass (normalizedHeight ω) r → physicalComponents s hgood :=
    Quotient.lift (fun a => componentIndex hgood (e.symm a)) (by
      intro a b hab
      apply Subtype.ext
      change SaturatedActualPhase.componentSeeds (e.symm a).1.2
          (hgood' (e.symm a)) =
        SaturatedActualPhase.componentSeeds (e.symm b).1.2
          (hgood' (e.symm b))
      apply Finset.ext
      intro k
      rw [SaturatedActualPhase.mem_componentSeeds,
        SaturatedActualPhase.mem_componentSeeds]
      have hab' : complementComponent (normalizedHeight ω) (e.symm a).1.1 =
          complementComponent (normalizedHeight ω) (e.symm b).1.1 := by
        change complementComponent (normalizedHeight ω) a.1 =
          complementComponent (normalizedHeight ω) b.1 at hab
        calc
          complementComponent (normalizedHeight ω) (e.symm a).1.1 =
              complementComponent (normalizedHeight ω) a.1 := by
            rw [← candidateEquiv_apply_val hs (e.symm a), e.apply_symm_apply]
          _ = complementComponent (normalizedHeight ω) b.1 := hab
          _ = complementComponent (normalizedHeight ω) (e.symm b).1.1 := by
            rw [← candidateEquiv_apply_val hs (e.symm b), e.apply_symm_apply]
      rw [hab'])
  let F : physicalComponents s hgood →
      RootedComponentClass (normalizedHeight ω) r := fun c =>
    Quotient.mk _ (e (componentRepresentative hgood c))
  refine ⟨F, G, ?_, ?_⟩
  · intro c
    change componentIndex hgood
      (e.symm (e (componentRepresentative hgood c))) = c
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact physicalComponent_componentRepresentative hgood c
  · intro q
    refine Quotient.inductionOn q ?_
    intro a
    dsimp only [F]
    rw [show G (Quotient.mk (rootedSeedSetoid (normalizedHeight ω) r) a) =
      componentIndex hgood (e.symm a) from rfl]
    apply Quotient.sound
    apply SaturatedActualPhase.complementComponent_eq_of_mem
    have ha : complementComponent (normalizedHeight ω) (e.symm a).1.1 =
        complementComponent (normalizedHeight ω) a.1 := by
      rw [← candidateEquiv_apply_val hs (e.symm a), e.apply_symm_apply]
    rw [candidateEquiv_apply_val, ← ha]
    exact representative_mem_component hgood (e.symm a)

private lemma complementComponent_eq_of_mem_physicalComponent {ω : Environment}
    {s : Finset OddFaceIndex} (hgood : GoodSeeds s ω) (i : ↥s)
    {j : OddFaceIndex} (hj : j ∈ physicalComponent hgood i) :
    complementComponent (normalizedHeight ω) j.1 =
      complementComponent (normalizedHeight ω) i.1.1 := by
  exact SaturatedActualPhase.complementComponent_eq_of_mem
    ((SaturatedActualPhase.mem_componentSeeds i.1.2
      (hgood i.1 i.2) j).mp hj)

private lemma physicalComponent_eq_of_mem {ω : Environment}
    {s : Finset OddFaceIndex} (hgood : GoodSeeds s ω) (i : ↥s)
    {j : OddFaceIndex} (hjs : j ∈ s) (hj : j ∈ physicalComponent hgood i) :
    physicalComponent hgood ⟨j, hjs⟩ = physicalComponent hgood i := by
  have hc := complementComponent_eq_of_mem_physicalComponent hgood i hj
  have hCj : (complementComponent (normalizedHeight ω) j.1).Finite := hgood j hjs
  have hCi : (complementComponent (normalizedHeight ω) i.1.1).Finite := hgood i.1 i.2
  change SaturatedActualPhase.componentSeeds j.2 hCj =
    SaturatedActualPhase.componentSeeds i.1.2 hCi
  apply Finset.ext
  intro k
  rw [SaturatedActualPhase.mem_componentSeeds,
    SaturatedActualPhase.mem_componentSeeds, hc]

private lemma active_physicalComponent_subset {ω : Environment}
    {s : Finset OddFaceIndex} {r : Finset Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (hr : r = rootedSeedCandidates x (2 * t))
    (hgood : GoodSeeds s ω) (i : ↥s)
    (ha : RootedActive (normalizedHeight ω) i.1.1 x t (2 * t)) :
    physicalComponent hgood i ⊆ s := by
  intro j hj
  have hc := complementComponent_eq_of_mem_physicalComponent hgood i hj
  have haj : RootedActive (normalizedHeight ω) j.1 x t (2 * t) :=
    (rootedActive_of_complementComponent_eq hc x t (2 * t)).mp ha
  obtain ⟨hC, hp, hl, hu⟩ := rootedActive_iff.mp haj
  have hjr : j.1 ∈ r := by
    rw [hr, mem_rootedSeedCandidates]
    refine ⟨?_, j.2⟩
    apply seed_mem_centeredFaceBox_of_active_of_dualRadius_le j.2 hC hp
    have hceil : 2 * t - 1 ≤ (⌈2 * t - 1⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  rw [← hs] at hjr
  obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hjr
  have hkj' : k = j := Subtype.ext hkj
  rwa [← hkj']

/-- A physical-component amplitude is either zero or its one common
potential; all inverse multiplicities collapse exactly. -/
private lemma componentAmplitude_eq_of_rooted {ω : Environment}
    {s : Finset OddFaceIndex} {r : Finset Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (hr : r = rootedSeedCandidates x (2 * t))
    (hgood : GoodSeeds s ω) (c : physicalComponents s hgood) :
    componentAmplitude t s hgood c x =
      if RootedActive (normalizedHeight ω)
          (componentRepresentative hgood c).1.1 x t (2 * t) then
        (componentPotentialOrZero (normalizedHeight ω)
          (componentRepresentative hgood c).1.1 x : ℝ)
      else 0 := by
  let i := componentRepresentative hgood c
  have hci : physicalComponent hgood i = c.1 :=
    physicalComponent_componentRepresentative hgood c
  by_cases ha : RootedActive (normalizedHeight ω) i.1.1 x t (2 * t)
  · rw [if_pos ha]
    have hsub : physicalComponent hgood i ⊆ s :=
      active_physicalComponent_subset hs hr hgood i ha
    have hindex (j : OddFaceIndex) (hjs : j ∈ s) :
        componentIndex hgood ⟨j, hjs⟩ = c ↔ j ∈ physicalComponent hgood i := by
      constructor
      · intro hjc
        have heq : physicalComponent hgood ⟨j, hjs⟩ = physicalComponent hgood i :=
          (congrArg Subtype.val hjc).trans hci.symm
        have hown : j ∈ physicalComponent hgood ⟨j, hjs⟩ :=
          (SaturatedActualPhase.mem_componentSeeds j.2
            (hgood j hjs) j).mpr (seed_mem_complementComponent _ _)
        rwa [heq] at hown
      · intro hj
        apply Subtype.ext
        change physicalComponent hgood ⟨j, hjs⟩ = c.1
        rw [← hci]
        exact physicalComponent_eq_of_mem hgood i hjs hj
    calc
      componentAmplitude t s hgood c x =
          ∑ j : s, if j.1 ∈ physicalComponent hgood i then
            markedTerm t j.1 x ω else 0 := by
        unfold componentAmplitude
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases hjc : componentIndex hgood j = c
        · rw [if_pos hjc, if_pos ((hindex j.1 j.2).mp hjc)]
        · rw [if_neg hjc, if_neg (fun hm => hjc ((hindex j.1 j.2).mpr hm))]
      _ = ∑ j ∈ s, if j ∈ physicalComponent hgood i then
          markedTerm t j x ω else 0 := by
        exact Finset.sum_coe_sort s (fun j =>
          if j ∈ physicalComponent hgood i then markedTerm t j x ω else 0)
      _ = ∑ j ∈ physicalComponent hgood i, markedTerm t j x ω := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun hj => hj.2, fun hj => ⟨hsub hj, hj⟩⟩
      _ = ∑ j ∈ physicalComponent hgood i,
          (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ)⁻¹ *
            (componentPotentialOrZero (normalizedHeight ω) i.1.1 x : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hc := complementComponent_eq_of_mem_physicalComponent hgood i hj
        have haj : RadiusActiveAt t j x ω := by
          rw [← rootedActive_iff_radiusActiveAt]
          exact (rootedActive_of_complementComponent_eq hc x t (2 * t)).mp ha
        rw [markedTerm, if_pos haj]
        unfold unsignedNormalizedSummand
        rw [componentMultiplicity_eq_of_mem
          ((SaturatedActualPhase.mem_componentSeeds i.1.2
            (hgood i.1 i.2) j).mp hj),
          componentPotentialOrZero_eq_of_complementComponent_eq hc]
      _ = (componentPotentialOrZero (normalizedHeight ω) i.1.1 x : ℝ) := by
        have hcard : (physicalComponent hgood i).card =
            componentMultiplicity (normalizedHeight ω) i.1.1 := by
          exact componentSeeds_card_eq_componentMultiplicity i.1.2
            (show (complementComponent (normalizedHeight ω) i.1.1).Finite from
              hgood i.1 i.2)
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        have hm : (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (componentMultiplicity_pos (hgood i.1 i.2)))
        rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  · rw [if_neg ha]
    unfold componentAmplitude
    apply Finset.sum_eq_zero
    intro j _hj
    by_cases hjc : componentIndex hgood j = c
    · rw [if_pos hjc, markedTerm, if_neg]
      intro hactive
      have heq : physicalComponent hgood j = physicalComponent hgood i :=
        (congrArg Subtype.val hjc).trans hci.symm
      have hown : j.1 ∈ physicalComponent hgood j :=
        (SaturatedActualPhase.mem_componentSeeds j.1.2
          (hgood j.1 j.2) j.1).mpr (seed_mem_complementComponent _ _)
      rw [heq] at hown
      have hc := complementComponent_eq_of_mem_physicalComponent hgood i hown
      have haj : RootedActive (normalizedHeight ω) j.1.1 x t (2 * t) :=
        (rootedActive_iff_radiusActiveAt j.1 x t).mpr hactive
      exact ha ((rootedActive_of_complementComponent_eq hc x t (2 * t)).mpr haj)
    · rw [if_neg hjc]

/-- The grouped physical-component quadratic form is exactly one squared
potential per active rooted component class. -/
theorem componentMoment_eq_rootedShellEnergy {ω : Environment}
    {s : Finset OddFaceIndex} {r : Finset Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (hr : r = rootedSeedCandidates x (2 * t))
    (hgood : GoodSeeds s ω) :
    componentMoment t s hgood x x =
      rootedShellEnergy (normalizedHeight ω) r x t (2 * t) := by
  let E := physicalComponentClassEquiv hs hgood
  let e := candidateEquiv hs
  unfold componentMoment rootedShellEnergy
  apply Fintype.sum_equiv E
  intro c
  rw [componentAmplitude_eq_of_rooted hs hr hgood c]
  let i := componentRepresentative hgood c
  have hEc : E c = Quotient.mk (rootedSeedSetoid (normalizedHeight ω) r) (e i) := rfl
  by_cases ha : RootedActive (normalizedHeight ω) i.1.1 x t (2 * t)
  · have hclass : RootedClassActive (normalizedHeight ω) r (E c) x t (2 * t) := by
      rw [hEc, rootedClassActive_mk]
      exact ha
    have hp : componentPotentialOrZero (normalizedHeight ω)
        (rootedClassRepresentative (E c)) x =
        componentPotentialOrZero (normalizedHeight ω) i.1.1 x := by
      rw [hEc]
      exact (componentPotentialOrZero_eq_of_complementComponent_eq
        (rootedClassRepresentative_mk_component (e i)) x).symm
    rw [if_pos ha, if_pos hclass, hp]
    ring
  · have hclass : ¬ RootedClassActive (normalizedHeight ω) r (E c) x t (2 * t) := by
      rw [hEc, rootedClassActive_mk]
      exact ha
    rw [if_neg ha, if_neg hclass]
    ring

private lemma image_commonDyadicCylinder_eq_rooted (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (commonDyadicCylinder D hfinite n n x x).image
        (fun i : OddFaceIndex => i.1) =
      rootedSeedCandidates x ((2 : ℝ) ^ n) := by
  rw [show commonDyadicCylinder D hfinite n n x x =
      (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x by
    simp [commonDyadicCylinder]]
  exact image_dyadicCandidates_eq_rooted D hfinite n x

/-- On the good finite-component event, native band `j+2` is exactly
source shell `j+1`: both are `(2^(j+1), 2^(j+2)]`. -/
theorem physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite (j + 2) (j + 2) x x) ω) :
    physicalSameScaleMoment D hfinite (j + 2) x x ω =
      sourceDyadicEnergy (normalizedHeight ω) x (j + 1) := by
  rw [physicalSameScaleMoment_of_good D hfinite (j + 2) x x hgood]
  let r := rootedSeedCandidates x ((2 : ℝ) ^ (j + 2))
  have hs : (commonDyadicCylinder D hfinite (j + 2) (j + 2) x x).image
      (fun i : OddFaceIndex => i.1) = r :=
    image_commonDyadicCylinder_eq_rooted D hfinite (j + 2) x
  have hr : r = rootedSeedCandidates x (2 * dyadicScale (j + 2)) := by
    dsimp only [r]
    rw [show j + 2 = (j + 1) + 1 by omega, dyadicScale_succ]
    simp only [pow_succ]
    ring_nf
  calc
    componentMoment (dyadicScale (j + 2))
        (commonDyadicCylinder D hfinite (j + 2) (j + 2) x x) hgood x x =
        rootedShellEnergy (normalizedHeight ω) r x
          (dyadicScale (j + 2)) (2 * dyadicScale (j + 2)) :=
      componentMoment_eq_rootedShellEnergy hs hr hgood
    _ = sourceDyadicEnergy (normalizedHeight ω) x (j + 1) := by
      rw [sourceDyadicEnergy, if_neg (by omega : j + 1 ≠ 0)]
      dsimp only [r]
      rw [show j + 2 = (j + 1) + 1 by omega, dyadicScale_succ]
      simp only [pow_succ]
      ring_nf

/-- The good-event qualification is almost sure under the supplied common
finiteness field. -/
theorem ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, physicalSameScaleMoment D hfinite (j + 2) x x ω =
      sourceDyadicEnergy (normalizedHeight ω) x (j + 1) := by
  filter_upwards [ae_goodSeeds D hfinite
    (commonDyadicCylinder D hfinite (j + 2) (j + 2) x x)] with ω hgood
  exact physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    D hfinite j x hgood

/-- Literal original one-copy normalized band second moment, identified with
the actual source dyadic energy.  No spectral variance identification is used. -/
theorem integral_originalSecondMoment_add_two_eq_sourceDyadicEnergy_succ
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ 2 ∂D.π) =
      ∫ ω, sourceDyadicEnergy (normalizedHeight ω) x (j + 1) ∂D.π := by
  have h := integral_originalSameScaleMoment S hfinite (j + 2) x x
    Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  calc
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ 2 ∂D.π) =
        ∫ ω, physicalSameScaleMoment D hfinite (j + 2) x x ω ∂D.π := by
      simpa only [pow_two] using h
    _ = ∫ ω, sourceDyadicEnergy (normalizedHeight ω) x (j + 1) ∂D.π :=
      integral_congr_ae (ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
        D hfinite j x)

/-- E3 and E5 give one uniform second-moment constant for every positive
source shell, on the same model and with the actual radius interface retained. -/
theorem exists_uniform_originalSecondMoment_add_two_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ 2 ∂D.π) ≤ Cp := by
  obtain ⟨Cp, hCp, hbound⟩ :=
    exists_uniform_sourceDyadicEnergy_momentBound D E hcross 1
  refine ⟨Cp, hCp, fun x j => ?_⟩
  rw [integral_originalSecondMoment_add_two_eq_sourceDyadicEnergy_succ
    S (actualOddFiniteField D E hradius) j x]
  simpa only [pow_one] using hbound x (j + 1)

private lemma integrable_originalBand_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) :
    Integrable (fun ω => AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω) D.π := by
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((AEActualBandData.measurable_normalizedValue Bm x).mul
      (AEActualBandData.measurable_normalizedValue Bn y)).aestronglyMeasurable
    (Bm.sameScaleValueBound * Bn.sameScaleValueBound)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |AEActualBandData.normalizedValue Bm x ω *
    AEActualBandData.normalizedValue Bn y ω| ≤ _
  rw [abs_mul]
  exact mul_le_mul
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω)
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω)
    (abs_nonneg _) Bm.sameScaleValueBound_nonneg

/-- The deterministic same-scale envelope bounds the actual original second
moment.  This is used only at the two initial native levels. -/
theorem integral_originalSecondMoment_le_sameScaleValueBound_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤
      (AEActualBandData.dyadicBand D hfinite n).sameScaleValueBound ^ 2 := by
  let B := AEActualBandData.dyadicBand D hfinite n
  have hint : Integrable (fun ω => (AEActualBandData.normalizedValue B x ω) ^ 2)
      D.π := by
    simpa only [pow_two] using integrable_originalBand_mul D hfinite n n x x
  calc
    (∫ ω, (AEActualBandData.normalizedValue B x ω) ^ 2 ∂D.π) ≤
        ∫ _ω, B.sameScaleValueBound ^ 2 ∂D.π := by
      apply integral_mono hint (integrable_const _)
      intro ω
      have h := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω
      have hp := pow_le_pow_left₀ (abs_nonneg
        (AEActualBandData.normalizedValue B x ω)) h 2
      simpa only [sq_abs] using hp
    _ = B.sameScaleValueBound ^ 2 := by simp

/-- The literal original-phase cumulative one-copy field through native level
`N`: there are exactly `N+1` dyadic summands. -/
noncomputable def cumulativeOriginalNormalizedValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω

/-- Exact E3 additivity for the original cumulative second moment. -/
theorem integral_cumulativeOriginalNormalizedValue_sq
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (x : Lattice) :
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 2 ∂D.π) =
      ∑ n ∈ Finset.range (N + 1), ∫ ω,
        (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π := by
  classical
  let s := Finset.range (N + 1)
  let f : ℕ → Environment → ℝ := fun n ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω
  change (∫ ω, (∑ n ∈ s, f n ω) ^ 2 ∂D.π) =
    ∑ n ∈ s, ∫ ω, (f n ω) ^ 2 ∂D.π
  calc
    (∫ ω, (∑ n ∈ s, f n ω) ^ 2 ∂D.π) =
        ∫ ω, ∑ i ∈ s, ∑ j ∈ s, f i ω * f j ω ∂D.π := by
      congr 1
      funext ω
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∫ ω, ∑ j ∈ s, f i ω * f j ω ∂D.π := by
      apply integral_finsetSum
      intro i _hi
      apply integrable_finsetSum
      intro j _hj
      exact integrable_originalBand_mul D hfinite i j x x
    _ = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, f i ω * f j ω ∂D.π := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply integral_finsetSum
      intro j _hj
      exact integrable_originalBand_mul D hfinite i j x x
    _ = ∑ i ∈ s, ∫ ω, f i ω * f i ω ∂D.π := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_eq_single i
      · intro j _hj hji
        exact S.integral_originalCrossMoment_of_ne hfinite (Ne.symm hji) x x
      · intro hnot
        exact (hnot hi).elim
    _ = ∑ n ∈ s, ∫ ω, (f n ω) ^ 2 ∂D.π := by simp only [pow_two]

/-- A uniform positive-source-shell estimate, together with the deterministic
initial envelopes, controls the cumulative second moment by the exact number
of retained dyadic levels. -/
theorem cumulativeOriginalNormalizedValue_sq_bound
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Cp : ℝ) (hCp : 0 < Cp)
    (hbound : ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ 2 ∂D.π) ≤ Cp)
    (N : ℕ) (x : Lattice) :
    0 ≤ (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 2 ∂D.π) ∧
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 2 ∂D.π) ≤
      (N + 1 : ℝ) *
        ((AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ 2 +
         (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ 2 + Cp) := by
  let K := (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ 2 +
    (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ 2 + Cp
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hterm (n : ℕ) :
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K := by
    rcases n with _ | _ | j
    · calc
        _ ≤ (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ 2 :=
          integral_originalSecondMoment_le_sameScaleValueBound_sq D hfinite 0 x
        _ ≤ K := by
          dsimp only [K]
          linarith [sq_nonneg
            (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound, hCp]
    · calc
        _ ≤ (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ 2 :=
          integral_originalSecondMoment_le_sameScaleValueBound_sq D hfinite 1 x
        _ ≤ K := by
          dsimp only [K]
          linarith [sq_nonneg
            (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound, hCp]
    · exact (hbound x j).trans (by
        dsimp only [K]
        linarith [sq_nonneg
          (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound,
          sq_nonneg (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound])
  refine ⟨integral_nonneg (fun ω => sq_nonneg _), ?_⟩
  rw [integral_cumulativeOriginalNormalizedValue_sq S hfinite N x]
  calc
    (∑ n ∈ Finset.range (N + 1), ∫ ω,
        (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤
        ∑ _n ∈ Finset.range (N + 1), K := by
      apply Finset.sum_le_sum
      intro n _hn
      exact hterm n
    _ = (N + 1 : ℝ) * K := by simp [nsmul_eq_mul]

@[simp] lemma dyadicBand_sameScaleValueBound_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound = 1 := by
  norm_num [AEActualBandData.sameScaleValueBound, dyadicScale]

@[simp] lemma dyadicBand_sameScaleValueBound_one (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound = 18 := by
  norm_num [AEActualBandData.sameScaleValueBound, dyadicScale]

/-- **Actual cumulative logarithmic second-moment estimate.**  On one model,
E3 orthogonality and the E5 first source-energy moment give a non-negative
second moment at most `(325 + Cp) * (1 + log₂(2^N))`.  The radius and crossing
interfaces remain explicit. -/
theorem exists_cumulativeOriginalNormalizedValue_log_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
      0 ≤ (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 2 ∂D.π) ∧
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ 2 ∂D.π) ≤
        C * (1 + Real.logb 2 ((2 : ℝ) ^ N)) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cp, hCp, hbound⟩ :=
    exists_uniform_originalSecondMoment_add_two_bound D E hradius hcross S
  refine ⟨325 + Cp, by positivity, fun N x => ?_⟩
  have h := cumulativeOriginalNormalizedValue_sq_bound S hfinite Cp hCp hbound N x
  have hlog : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  refine ⟨h.1, ?_⟩
  calc
    (∫ ω, cumulativeOriginalNormalizedValue D hfinite N x ω ^ 2 ∂D.π) ≤
        (N + 1 : ℝ) *
          ((AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ 2 +
           (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ 2 + Cp) := h.2
    _ = (325 + Cp) * (1 + Real.logb 2 ((2 : ℝ) ^ N)) := by
      rw [dyadicBand_sameScaleValueBound_zero,
        dyadicBand_sameScaleValueBound_one, hlog]
      ring

end
end SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand

open Components InfiniteVolume ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments

noncomputable section

/-- The conditional physical moment is nonnegative on every environment. -/
theorem physicalSameScaleMoment_self_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) (ω : Environment) :
    0 ≤ physicalSameScaleMoment D hfinite n x x ω := by
  classical
  by_cases hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x x) ω
  · rw [physicalSameScaleMoment_of_good D hfinite n x x hgood]
    exact componentMoment_self_nonneg (dyadicScale n) _ hgood x
  · unfold physicalSameScaleMoment
    dsimp only
    rw [dif_neg hgood]

end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
