import SquareIce.Components.SaturatedActualDyadicBand
import SquareIce.Components.AEPhaseSwitchedActualBand

/-!
# Checkerboard covariance and reconstruction for the saturated actual band

Seed saturation makes every even seed displacement a relabelling with the same
values.  This gives one two-phase bounded field with pointwise covariance
under every lattice translation, including odd translations.

Saturating at every odd face also marks a physical complementary component once
for each of its odd faces.  We make the resulting multiplicity explicit.  On a
finite component, the complete signed field is exactly `|C|` times its one-seed
signed field.  Consequently division by this literal cardinality, not the bare
sum, reconstructs an even-to-odd normalized-height increment.  The same exact
identity is transported to any fully exhausted dyadic partial cylinder.

No global finite-range field, Gibbs law, conditional sign independence, uniform
moment estimate, or changing-cell corrector statistic is supplied.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace ComponentBandBridge
namespace SaturatedActualPhase

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- Membership makes two complementary-component representatives describe the
same literal component. -/
theorem complementComponent_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed) :
    complementComponent h v = complementComponent h seed := by
  ext w
  change Relation.EqvGen (OddOpenStep h) v w ↔
    Relation.EqvGen (OddOpenStep h) seed w
  constructor
  · exact fun hvw => Relation.EqvGen.trans _ _ _ hv hvw
  · exact fun hsw => Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hv) hsw

/-- Finiteness is independent of the representative of a component. -/
theorem finiteComponent_iff_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed) :
    (complementComponent h v).Finite ↔ (complementComponent h seed).Finite := by
  rw [complementComponent_eq_of_mem hv]

/-- The constructed potential depends only on the component, not on which odd
face is used as its marked representative. -/
theorem componentPotential_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    componentPotential h v hCv = componentPotential h seed hCs := by
  have heq := complementComponent_eq_of_mem hv
  let F : (Σ' C : Set Lattice, C.Finite) → (Lattice → ℤ) := fun P z =>
    oneFormPotential (componentForm 1 (evenSpin h) P.1) z -
      oneFormPotential (componentForm 1 (evenSpin h) P.1)
        (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor
  have hpair : (⟨complementComponent h v, hCv⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h seed, hCs⟩ :=
    PSigma.ext heq (proof_irrel_heq _ _)
  change F ⟨complementComponent h v, hCv⟩ =
    F ⟨complementComponent h seed, hCs⟩
  exact congrArg F hpair

/-- Zero-on-infinite extension of representative independence. -/
theorem componentPotentialOrZero_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed) (x : Lattice) :
    componentPotentialOrZero h v x = componentPotentialOrZero h seed x := by
  by_cases hCs : (complementComponent h seed).Finite
  · have hCv : (complementComponent h v).Finite :=
      (finiteComponent_iff_of_mem hv).mpr hCs
    rw [componentPotentialOrZero_of_finite hCv,
      componentPotentialOrZero_of_finite hCs]
    exact congrFun (componentPotential_eq_of_mem hv hCv hCs) x
  · have hCv : ¬ (complementComponent h v).Finite := fun hfin =>
      hCs ((finiteComponent_iff_of_mem hv).mp hfin)
    rw [componentPotentialOrZero_of_infinite hCv,
      componentPotentialOrZero_of_infinite hCs]


/-- Pick the odd-face index carried by any member of a component. -/
def oddIndexOfMem {h : Lattice → ℤ} {seed v : Lattice} (hseed : OddFace seed)
    (hv : v ∈ complementComponent h seed) : OddFaceIndex :=
  ⟨v, oddFace_of_mem_complementComponent hseed hv⟩

/-- All marked odd-face representatives of one finite component.  Different
members of this finite set name the same physical component. -/
noncomputable def componentSeeds {h : Lattice → ℤ} {seed : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite) :
    Finset OddFaceIndex :=
  hC.toFinset.attach.map
    { toFun := fun x => oddIndexOfMem hseed (hC.mem_toFinset.mp x.2)
      inj' := by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun i : OddFaceIndex => i.1) hxy }

@[simp] theorem mem_componentSeeds {h : Lattice → ℤ} {seed : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (i : OddFaceIndex) :
    i ∈ componentSeeds hseed hC ↔ i.1 ∈ complementComponent h seed := by
  classical
  unfold componentSeeds
  constructor
  · intro hi
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_map.mp hi
    exact hC.mem_toFinset.mp x.2
  · intro hi
    let x : {x // x ∈ hC.toFinset} := ⟨i.1, hC.mem_toFinset.mpr hi⟩
    apply Finset.mem_map.mpr
    refine ⟨x, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

/-- Every representative in `componentSeeds` has exactly the same physical
signed summand. -/
theorem saturatedSummand_eq_of_mem {ω : Environment} {seed v : Lattice}
    (hseed : OddFace seed) (hv : v ∈ complementComponent (normalizedHeight ω) seed)
    (x : Lattice) :
    AEActualBandData.saturatedSummand (oddIndexOfMem hseed hv) x ω =
      AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
  unfold AEActualBandData.saturatedSummand oddIndexOfMem
  rw [oddSpin_eq_on_complementComponent (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hv,
    componentPotentialOrZero_eq_of_mem hv]

/-- The complete saturated field on one finite component is its cardinality
times the one-representative signed field. -/
theorem completeCylinder_componentSeeds {ω : Environment} {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) (x : Lattice) :
    AEActualBandData.completeCylinder (componentSeeds hseed hC) x ω =
      ((componentSeeds hseed hC).card : ℝ) *
        AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
  classical
  unfold AEActualBandData.completeCylinder
  calc
    (∑ i ∈ componentSeeds hseed hC, AEActualBandData.saturatedSummand i x ω) =
        ∑ _i ∈ componentSeeds hseed hC,
          AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
      apply Finset.sum_congr rfl
      intro i hi
      have hmem := (mem_componentSeeds hseed hC i).mp hi
      exact saturatedSummand_eq_of_mem hseed hmem x
    _ = (componentSeeds hseed hC).card •
          AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := Finset.sum_const _
    _ = ((componentSeeds hseed hC).card : ℝ) *
          AEActualBandData.saturatedSummand ⟨seed, hseed⟩ x ω := by
      simp [nsmul_eq_mul]

/-- A finite component contains its seed, so its multiplicity is nonzero. -/
theorem componentSeeds_card_pos {h : Lattice → ℤ} {seed : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite) :
    0 < (componentSeeds hseed hC).card := by
  apply Finset.card_pos.mpr
  exact ⟨⟨seed, hseed⟩, (mem_componentSeeds hseed hC _).mpr
    (seed_mem_complementComponent h seed)⟩

/-- One signed component summand reconstructs an oriented even-to-odd height
increment exactly. -/
theorem height_sub_eq_saturatedSummand_sub {ω : Environment} {seed u v : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      AEActualBandData.saturatedSummand ⟨seed, hseed⟩ v ω -
        AEActualBandData.saturatedSummand ⟨seed, hseed⟩ u ω := by
  have hg := component_gradient_factor (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) 1
    (oddSpin (normalizedHeight ω) seed) (Or.inl rfl)
    (componentPotential_gradient (normalizedHeight ω) seed hC)
    huv hu hv (oddSpin_eq_on_complementComponent (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hv)
  have hgR := congrArg (fun z : ℤ => (z : ℝ)) hg
  simp only [one_mul, Int.cast_mul, Int.cast_sub] at hgR
  unfold AEActualBandData.saturatedSummand
  rw [componentPotentialOrZero_of_finite hC, componentPotentialOrZero_of_finite hC]
  rw [Int.cast_sub]
  calc
    (normalizedHeight ω v : ℝ) - (normalizedHeight ω u : ℝ) =
        (oddSpin (normalizedHeight ω) seed : ℝ) *
          ((componentPotential (normalizedHeight ω) seed hC v : ℝ) -
            (componentPotential (normalizedHeight ω) seed hC u : ℝ)) := hgR.symm
    _ = _ := by ring

/-- The unweighted saturated difference is `|C|` times the raw normalized
height gradient on an edge entering `C`. -/
theorem completeCylinder_sub_componentSeeds {ω : Environment} {seed u v : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed) :
    AEActualBandData.completeCylinder (componentSeeds hseed hC) v ω -
        AEActualBandData.completeCylinder (componentSeeds hseed hC) u ω =
      ((componentSeeds hseed hC).card : ℝ) *
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) := by
  rw [completeCylinder_componentSeeds hseed hC,
    completeCylinder_componentSeeds hseed hC,
    ← mul_sub, ← height_sub_eq_saturatedSummand_sub hseed hC huv hu hv]

/-- Dividing by the literal component cardinality reconstructs the normalized
height increment.  The inverse is nonzero-denominator justified by the seed. -/
theorem height_sub_eq_invCard_mul_completeCylinder_sub
    {ω : Environment} {seed u v : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      ((componentSeeds hseed hC).card : ℝ)⁻¹ *
        (AEActualBandData.completeCylinder (componentSeeds hseed hC) v ω -
          AEActualBandData.completeCylinder (componentSeeds hseed hC) u ω) := by
  rw [completeCylinder_sub_componentSeeds hseed hC huv hu hv, ← mul_assoc,
    inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (componentSeeds_card_pos hseed hC))


/-- Exhausted dyadic partial cylinders retain the same exact inverse-cardinality
height reconstruction; no limit or infinite-family estimate is needed. -/
theorem height_sub_eq_invCard_mul_dyadicPartial_sub
    {D : StationaryModel} (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {ω : Environment} {seed u v : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∈ complementComponent (normalizedHeight ω) seed)
    (N : ℕ)
    (hexv : AEActualBandData.CylinderExhausted D hfinite N
      (componentSeeds hseed hC) v ω)
    (hexu : AEActualBandData.CylinderExhausted D hfinite N
      (componentSeeds hseed hC) u ω) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      ((componentSeeds hseed hC).card : ℝ)⁻¹ *
        (AEActualBandData.dyadicPartialCylinder D hfinite N
            (componentSeeds hseed hC) v ω -
          AEActualBandData.dyadicPartialCylinder D hfinite N
            (componentSeeds hseed hC) u ω) := by
  rw [height_sub_eq_invCard_mul_completeCylinder_sub hseed hC huv hu hv,
    ← AEActualBandData.dyadicPartialCylinder_eq_complete D hfinite N _ _ _ hexv,
    ← AEActualBandData.dyadicPartialCylinder_eq_complete D hfinite N _ _ _ hexu]

namespace Fields

variable {D : StationaryModel}

/-- After the implicit permutation of odd-face labels, an even seed shift has
exactly the same values as the original saturated family. -/
theorem value_shiftedSeeds_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    (B.shiftedSeeds z hz).value x ω = B.value x ω := by
  rw [B.value_shiftedSeeds z hz x ω]
  have hcov := B.value_translate_of_isSeedSaturated hs z hz x (translate (-z) ω)
  simpa only [translate_translate, add_neg_cancel, translate_zero] using hcov.symm

/-- Consequently every source-phase translated representative has the same
literal band value; its labels and AE finiteness witnesses need not be equal. -/
theorem value_phaseTranslatedData_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (σ : Phase) (z y : Lattice) (ω : Environment) :
    (B.phaseTranslatedData σ z).value y ω = B.value y ω := by
  exact value_shiftedSeeds_of_isSeedSaturated B hs _ _ y ω

/-- The same identification after either checkerboard phase anchor. -/
theorem phaseValue_phaseTranslatedData_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (τ σ : Phase) (z x : Lattice) (ω : Environment) :
    (B.phaseTranslatedData σ z).phaseValue τ x ω = B.phaseValue τ x ω := by
  exact value_phaseTranslatedData_of_isSeedSaturated B hs σ z
    (x - phaseAnchor τ) (translate (phaseAnchor τ) ω)

/-- One saturated band has exact two-phase covariance under every translation.
The phase increment is the actual checkerboard parity of `z`. -/
theorem phaseValue_translate_of_isSeedSaturated
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (σ : Phase) (z x : Lattice) (ω : Environment) :
    B.phaseValue (σ + phaseIncrement z) x (translate z ω) =
      B.phaseValue σ (x + z) ω := by
  calc
    B.phaseValue (σ + phaseIncrement z) x (translate z ω) =
        (B.phaseTranslatedData σ z).phaseValue (σ + phaseIncrement z) x
          (translate z ω) :=
      (phaseValue_phaseTranslatedData_of_isSeedSaturated B hs _ σ z x
        (translate z ω)).symm
    _ = B.phaseValue σ (x + z) ω := B.phaseValue_phaseTranslatedData_translate σ z x ω

end Fields

/-- Bounded measurable data on the two literal checkerboard phases, covariant
under every environment translation.  This deliberately carries `Phase`;
erasing it would discard the odd-translation information. -/
structure BoundedCovariantPhaseFaceField where
  toFun : Phase → Environment → Lattice → ℝ
  measurable_toFun : ∀ σ x, Measurable (fun ω => toFun σ ω x)
  bound : ℝ
  norm_le : ∀ σ ω x, ‖toFun σ ω x‖ ≤ bound
  covariant : ∀ σ z ω x,
    toFun (σ + phaseIncrement z) (translate z ω) x = toFun σ ω (x + z)

namespace Fields

variable {D : StationaryModel}

/-- Package one seed-saturated actual band as a bounded two-phase covariant
field.  The bound is the existing explicit same-scale geometric bound. -/
noncomputable def toBoundedCovariantPhaseFaceField
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated) :
    BoundedCovariantPhaseFaceField where
  toFun σ ω x := B.phaseValue σ x ω
  measurable_toFun := B.measurable_phaseValue
  bound := B.sameScaleValueBound
  norm_le := fun σ ω x => B.norm_phaseValue_le σ x ω
  covariant σ z ω x := phaseValue_translate_of_isSeedSaturated B hs σ z x ω

@[simp] theorem toBoundedCovariantPhaseFaceField_apply
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (σ : Phase) (ω : Environment) (x : Lattice) :
    (Fields.toBoundedCovariantPhaseFaceField B hs).toFun σ ω x = B.phaseValue σ x ω := rfl

/-- Every actual dyadic band has this bounded full checkerboard covariance. -/
noncomputable def dyadicPhaseField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    BoundedCovariantPhaseFaceField :=
  Fields.toBoundedCovariantPhaseFaceField
    (ComponentBandBridge.AEActualBandData.dyadicBand D hfinite n)
    (ComponentBandBridge.AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)

/-- Phase-one evaluation is exactly the odd-anchor construction on the same
band; no changed field or auxiliary sign model is introduced. -/
theorem dyadicPhaseField_one (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (x : Lattice) (ω : Environment) :
    (dyadicPhaseField D hfinite n).toFun 1 ω x =
      (ComponentBandBridge.AEActualBandData.dyadicBand D hfinite n).value (x - phaseOneAnchor)
        (translate phaseOneAnchor ω) := by
  change (ComponentBandBridge.AEActualBandData.dyadicBand D hfinite n).phaseValue 1 x ω = _
  exact (ComponentBandBridge.AEActualBandData.dyadicBand D hfinite n).phaseValue_one x ω

end Fields

/-- The augmented-environment form of covariance, with literal phase addition
and no discarded odd sector. -/
theorem augmented_covariant (F : BoundedCovariantPhaseFaceField)
    (z x : Lattice) (a : Ω) :
    F.toFun (augTranslate z a).2 (augTranslate z a).1 x =
      F.toFun a.2 a.1 (x + z) := by
  change F.toFun (phaseIncrement z + a.2) (translate z a.1) x =
    F.toFun a.2 a.1 (x + z)
  rw [add_comm, F.covariant]

end
end SaturatedActualPhase
end ComponentBandBridge
end SquareIce

namespace SquareIce.Analysis.AugmentedCutoffSpectral

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.ComponentBandBridge

/-- The actual augmented physical Hilbert space. -/
noncomputable abbrev H (D : StationaryModel) := Lp ℂ 2 (PhaseAugmented.law D)

/-- Evaluation at the origin of a bounded covariant physical face field. -/
noncomputable def fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) : H D := by
  let f : PhaseAugmented.Ω → ℂ := fun a => (F.toFun a.2 a.1 0 : ℂ)
  have hfmeas : Measurable f := by
    classical
    have hsplit : f = fun a => if a.2 = 0 then
        (F.toFun 0 a.1 0 : ℂ) else (F.toFun 1 a.1 0 : ℂ) := by
      funext a
      rcases phase_anchor_eq_zero_or_one a.2 with hσ | hσ <;> simp [f, hσ]
    rw [hsplit]
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    · exact Complex.continuous_ofReal.measurable.comp
        ((F.measurable_toFun 0 0).comp measurable_fst)
    · exact Complex.continuous_ofReal.measurable.comp
        ((F.measurable_toFun 1 0).comp measurable_fst)
  have hf : MemLp f 2 (PhaseAugmented.law D) :=
    MemLp.of_bound hfmeas.aestronglyMeasurable F.bound (ae_of_all _ fun a => by
      change ‖(F.toFun a.2 a.1 (0 : Lattice) : ℂ)‖ ≤ F.bound
      simpa only [Complex.norm_real] using F.norm_le a.2 a.1 0)
  exact hf.toLp f

private lemma coeFn_fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) :
    fieldObservable D F =ᵐ[PhaseAugmented.law D]
      fun a => (F.toFun a.2 a.1 0 : ℂ) := by
  unfold fieldObservable
  apply MemLp.coeFn_toLp

/-- Augmented translation of the origin observable is exactly evaluation at
the translated face, including odd translations and their phase change. -/
theorem translateLp_fieldObservable (D : StationaryModel)
    (F : SaturatedActualPhase.BoundedCovariantPhaseFaceField) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (fieldObservable D F) =ᵐ[PhaseAugmented.law D]
      fun a => (F.toFun a.2 a.1 z : ℂ) := by
  filter_upwards [PhaseAugmented.coeFn_translateLp D 2 z (fieldObservable D F),
    PhaseAugmented.ae_comp (PhaseAugmented.measurePreserving_augTranslate D z)
      (coeFn_fieldObservable D F)] with a htrans hfield
  rw [htrans, hfield]
  simpa using congrArg Complex.ofReal (SaturatedActualPhase.augmented_covariant F z 0 a)

end SquareIce.Analysis.AugmentedCutoffSpectral
