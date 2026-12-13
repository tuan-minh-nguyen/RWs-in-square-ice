import SquareIce.Components.Bands.PhaseSwitchedActualBand
import SquareIce.Components.Bands.AlmostEverywhereActualBand

/-!
# Almost-everywhere marked bands with checkerboard-phase covariance

This module combines the literal zero-on-infinite extension of
`AEActualBandData` with the odd-anchor construction of
`PhaseSwitchedActualBand`. Stationarity supplies only the almost-everywhere
finiteness fields of shifted marked data. The signed summand, active
component, value, and phase covariance identities are pointwise: on an
infinite component both sides of the relevant identity vanish.

No Gibbs measure or DKKLM estimate is constructed here. The existing
`ofDKKLMRadiusTail` constructor can be used as input, with its tail hypotheses
left explicit.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume ComponentTranslation
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel

noncomputable section

lemma evenFace_neg {z : Lattice} (hz : EvenFace z) : EvenFace (-z) := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨-k, ?_⟩
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

/-- Finiteness of the literal component is preserved and reflected by an
even translation, with the seed translated in the opposite direction. -/
lemma finiteComponentAt_translate_iff (ω : Environment) {z : Lattice}
    (hz : EvenFace z) (seed : Lattice) :
    FiniteComponentAt seed (translate z ω) ↔ FiniteComponentAt (seed + z) ω := by
  change (complementComponent (normalizedHeight (translate z ω)) seed).Finite ↔
    (complementComponent (normalizedHeight ω) (seed + z)).Finite
  constructor
  · intro hCt
    have hbase : (complementComponent (normalizedHeight (translate z ω))
        ((seed + z) + (-z))).Finite := by
      simpa only [add_assoc, add_neg_cancel, add_zero] using hCt
    have h := finite_complementComponent_normalizedHeight_translate
      (translate z ω) (evenFace_neg hz) (seed + z) hbase
    simpa only [translate_translate, neg_add_cancel, translate_zero] using h
  · intro hC
    exact finite_complementComponent_normalizedHeight_translate ω hz seed hC

/-- The signed zero-on-infinite summand has exact pointwise even-translation
covariance. No finiteness hypothesis is needed: if one side is infinite,
translation invariance makes the other side infinite as well. -/
theorem oddSpin_mul_componentPotentialOrZero_normalizedHeight_translate
    (ω : Environment) {z : Lattice} (hz : EvenFace z) {seed : Lattice}
    (hseed : OddFace seed) (x : Lattice) :
    (oddSpin (normalizedHeight (translate z ω)) seed : ℝ) *
        (componentPotentialOrZero (normalizedHeight (translate z ω)) seed x : ℝ) =
      (oddSpin (normalizedHeight ω) (seed + z) : ℝ) *
        (componentPotentialOrZero (normalizedHeight ω) (seed + z) (x + z) : ℝ) := by
  by_cases hC : FiniteComponentAt (seed + z) ω
  · have hCt : FiniteComponentAt seed (translate z ω) :=
      (finiteComponentAt_translate_iff ω hz seed).mpr hC
    rw [componentPotentialOrZero_of_finite hCt,
      componentPotentialOrZero_of_finite hC]
    exact oddSpin_mul_componentPotential_normalizedHeight_translate
      ω hz hseed hC hCt x
  · have hCt : ¬ FiniteComponentAt seed (translate z ω) := fun ht =>
      hC ((finiteComponentAt_translate_iff ω hz seed).mp ht)
    rw [componentPotentialOrZero_of_infinite hCt,
      componentPotentialOrZero_of_infinite hC]
    simp

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- Shift every marked seed by `-z`. Its finiteness field is genuinely only
almost sure and is obtained from `D.stationary`, not asserted on every
environment. -/
def shiftedSeeds (z : Lattice) (hz : EvenFace z) : AEActualBandData D ι where
  seed i := B.seed i - z
  oddSeed i := ActualBandData.oddFace_sub_of_even (B.oddSeed i) hz
  seed_injective := by
    intro i j hij
    apply B.seed_injective
    exact sub_left_injective hij
  scale := B.scale
  finiteComponent_ae i := by
    filter_upwards [(D.stationary (-z)).quasiMeasurePreserving.tendsto_ae.eventually
      (B.finiteComponent_ae i)] with ω hC
    change (complementComponent (normalizedHeight ω) (B.seed i - z)).Finite
    change (complementComponent (normalizedHeight (translate (-z) ω))
      (B.seed i)).Finite at hC
    have hbase : (complementComponent (normalizedHeight (translate (-z) ω))
        ((B.seed i - z) + z)).Finite := by
      simpa only [sub_add_cancel] using hC
    have hshift := finite_complementComponent_normalizedHeight_translate
      (translate (-z) ω) hz (B.seed i - z) hbase
    simpa only [translate_translate, add_neg_cancel, translate_zero] using hshift

@[simp] lemma shiftedSeeds_seed (z : Lattice) (hz : EvenFace z) (i : ι) :
    (B.shiftedSeeds z hz).seed i = B.seed i - z := rfl

@[simp] lemma shiftedSeeds_scale (z : Lattice) (hz : EvenFace z) :
    (B.shiftedSeeds z hz).scale = B.scale := rfl

/-- A representative environment on which the shifted component is finite.
This exposes the finite-component event rather than hiding it in a global
finiteness premise. -/
theorem ae_finiteComponent_shiftedSeeds (z : Lattice) (hz : EvenFace z)
    (i : ι) : ∀ᵐ ω ∂D.π,
      FiniteComponentAt ((B.shiftedSeeds z hz).seed i) ω :=
  (B.shiftedSeeds z hz).finiteComponent_ae i

/-- The active literal component at the translated environment is exactly the
original active component at the translated face. -/
theorem isActiveAt_shiftedSeeds_translate_iff (z : Lattice) (hz : EvenFace z)
    (i : ι) (x : Lattice) (ω : Environment) :
    B.IsActiveAt i (x + z) ω ↔
      (B.shiftedSeeds z hz).IsActiveAt i x (translate z ω) := by
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    have hbase : FiniteComponentAt ((B.seed i - z) + z) ω := by
      simpa only [sub_add_cancel] using hC
    have hCt : FiniteComponentAt (B.seed i - z) (translate z ω) :=
      (finiteComponentAt_translate_iff ω hz (B.seed i - z)).mpr hbase
    have hpred := (sameScale_predicate_normalizedHeight_translate
      ω hz (B.seed i - z) x hbase hCt B.scale).mpr (by
        simpa only [sub_add_cancel] using And.intro hp (And.intro hl hu))
    exact ⟨hCt, hpred⟩
  · rintro ⟨hCt, hp, hl, hu⟩
    have hbase : FiniteComponentAt ((B.seed i - z) + z) ω :=
      (finiteComponentAt_translate_iff ω hz (B.seed i - z)).mp hCt
    have hC : FiniteComponentAt (B.seed i) ω := by
      simpa only [sub_add_cancel] using hbase
    have hpred := (sameScale_predicate_normalizedHeight_translate
      ω hz (B.seed i - z) x hbase hCt B.scale).mp ⟨hp, hl, hu⟩
    refine ⟨hC, ?_⟩
    simpa only [sub_add_cancel] using hpred

/-- The finite active component families agree at every environment. -/
theorem components_shiftedSeeds_translate (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    B.components (x + z) ω =
      (B.shiftedSeeds z hz).components x (translate z ω) := by
  ext i
  rw [B.mem_components, (B.shiftedSeeds z hz).mem_components]
  exact B.isActiveAt_shiftedSeeds_translate_iff z hz i x ω

/-- Exact pointwise covariance of the zero-on-infinite band value. -/
theorem value_shiftedSeeds_translate (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    (B.shiftedSeeds z hz).value x (translate z ω) =
      B.value (x + z) ω := by
  unfold value
  rw [← B.components_shiftedSeeds_translate z hz x ω]
  apply Finset.sum_congr rfl
  intro i _hi
  simpa only [shiftedSeeds_seed, sub_add_cancel] using
    (oddSpin_mul_componentPotentialOrZero_normalizedHeight_translate
      ω hz ((B.shiftedSeeds z hz).oddSeed i) x)

/-- The same covariance at an arbitrary displayed environment, using its
translated preimage. -/
theorem value_shiftedSeeds (z : Lattice) (hz : EvenFace z)
    (x : Lattice) (ω : Environment) :
    (B.shiftedSeeds z hz).value x ω =
      B.value (x + z) (translate (-z) ω) := by
  have h := B.value_shiftedSeeds_translate z hz x (translate (-z) ω)
  simpa only [translate_translate, add_neg_cancel, translate_zero] using h

/-- Phase zero is evaluated in place and phase one after the fixed odd
anchor.  Infinite components contribute through `componentPotentialOrZero`. -/
noncomputable def phaseValue (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  B.value (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

@[simp] lemma phaseValue_zero (x : Lattice) (ω : Environment) :
    B.phaseValue 0 x ω = B.value x ω := by
  simp [phaseValue]

lemma phaseValue_one (x : Lattice) (ω : Environment) :
    B.phaseValue 1 x ω =
      B.value (x - phaseOneAnchor) (translate phaseOneAnchor ω) := by
  simp [phaseValue]

/-- The phase-one value is genuinely evaluated at the odd-shifted environment;
it is not a second independent sign model. -/
lemma phaseValue_one_eq_sum (x : Lattice) (ω : Environment) :
    B.phaseValue 1 x ω = ∑ i ∈
      B.components (x - phaseOneAnchor) (translate phaseOneAnchor ω),
      (oddSpin (normalizedHeight (translate phaseOneAnchor ω)) (B.seed i) : ℝ) *
        (componentPotentialOrZero
          (normalizedHeight (translate phaseOneAnchor ω)) (B.seed i)
          (x - phaseOneAnchor) : ℝ) := by
  rw [phaseValue_one]
  rfl

/-- The phase-dependent translated marked representative.  Its a.e.
finiteness field is the one proved by stationarity in `shiftedSeeds`. -/
noncomputable def phaseTranslatedData (σ : Phase) (z : Lattice) :
    AEActualBandData D ι :=
  B.shiftedSeeds (ActualBandData.phaseDisplacement σ z) (ActualBandData.evenFace_phaseDisplacement σ z)

@[simp] lemma phaseTranslatedData_scale (σ : Phase) (z : Lattice) :
    (B.phaseTranslatedData σ z).scale = B.scale := rfl

@[simp] lemma phaseTranslatedData_seed (σ : Phase) (z : Lattice) (i : ι) :
    (B.phaseTranslatedData σ z).seed i =
      B.seed i - ActualBandData.phaseDisplacement σ z := rfl

/-- Pointwise covariance including odd translations.  The source phase and
its translated representative are explicit in the statement. -/
theorem phaseValue_phaseTranslatedData_translate (σ : Phase) (z x : Lattice)
    (ω : Environment) :
    (B.phaseTranslatedData σ z).phaseValue (σ + phaseIncrement z) x
        (translate z ω) = B.phaseValue σ (x + z) ω := by
  let a := phaseAnchor σ
  let b := phaseAnchor (σ + phaseIncrement z)
  let d := ActualBandData.phaseDisplacement σ z
  have hd : EvenFace d := ActualBandData.evenFace_phaseDisplacement σ z
  have henv : translate b (translate z ω) = translate d (translate a ω) := by
    rw [translate_translate, translate_translate]
    congr 1
    dsimp [d, b, a, ActualBandData.phaseDisplacement]
    abel
  change (B.phaseTranslatedData σ z).value (x - b)
      (translate b (translate z ω)) =
    B.value ((x + z) - a) (translate a ω)
  rw [henv]
  change (B.shiftedSeeds d hd).value (x - b) (translate d (translate a ω)) = _
  rw [B.value_shiftedSeeds_translate d hd]
  apply congrArg (fun y : Lattice => B.value y (translate a ω))
  dsimp [d, b, a, ActualBandData.phaseDisplacement]
  abel

lemma measurable_phaseValue (σ : Phase) (x : Lattice) :
    Measurable (fun ω => B.phaseValue σ x ω) := by
  exact (B.measurable_value _).comp (measurable_translate _)

lemma norm_phaseValue_le (σ : Phase) (x : Lattice) (ω : Environment) :
    ‖B.phaseValue σ x ω‖ ≤ B.sameScaleValueBound := by
  exact B.norm_value_le_sameScaleValueBound _ _

/-- The observable restricted to its actual input phase sector. -/
def sectorValue (σ : Phase) (x : Lattice) : Ω → ℝ := fun a =>
  if a.2 = σ then B.phaseValue σ x a.1 else 0

lemma measurable_sectorValue (σ : Phase) (x : Lattice) :
    Measurable (B.sectorValue σ x) := by
  exact Measurable.ite (measurable_snd (measurableSet_singleton σ))
    ((B.measurable_phaseValue σ x).comp measurable_fst) measurable_const

lemma norm_sectorValue_le (σ : Phase) (x : Lattice) (a : Ω) :
    ‖B.sectorValue σ x a‖ ≤ B.sameScaleValueBound := by
  by_cases h : a.2 = σ
  · simp only [sectorValue, if_pos h]
    exact B.norm_phaseValue_le σ x a.1
  · simp only [sectorValue, if_neg h, norm_zero]
    exact B.sameScaleValueBound_nonneg

/-- Pointwise covariance on the phase-augmented space.  No exceptional set is
needed in this deterministic identity. -/
theorem sectorValue_phaseTranslatedData_augTranslate (σ : Phase) (z x : Lattice)
    (a : Ω) :
    (B.phaseTranslatedData σ z).sectorValue (σ + phaseIncrement z) x
        (augTranslate z a) = B.sectorValue σ (x + z) a := by
  rcases a with ⟨ω, τ⟩
  by_cases hτ : τ = σ
  · subst τ
    have hleft : phaseIncrement z + σ = σ + phaseIncrement z := add_comm _ _
    simp only [sectorValue, augTranslate, hleft, if_true]
    simpa only [add_comm] using
      B.phaseValue_phaseTranslatedData_translate σ z x ω
  · have hleft : phaseIncrement z + τ ≠ σ + phaseIncrement z := by
      intro heq
      apply hτ
      apply add_left_cancel (a := phaseIncrement z)
      simpa only [add_comm] using heq
    simp only [sectorValue, augTranslate, hτ, hleft, if_false]

/-- The bounded representative on one phase sector, in every augmented `Lp`. -/
noncomputable def sectorBandLp (σ : Phase) (x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p (law D) := by
  have hm : Measurable (fun a : Ω => (B.sectorValue σ x a : ℂ)) :=
    Complex.measurable_ofReal.comp (B.measurable_sectorValue σ x)
  exact (MemLp.of_bound hm.aestronglyMeasurable B.sameScaleValueBound
    (ae_of_all _ (fun a => by
      simpa only [Complex.norm_real] using B.norm_sectorValue_le σ x a))).toLp _

lemma coeFn_sectorBandLp (σ : Phase) (x : Lattice) (p : ℝ≥0∞) :
    B.sectorBandLp σ x p =ᵐ[law D] fun a => (B.sectorValue σ x a : ℂ) := by
  unfold sectorBandLp
  exact MemLp.coeFn_toLp _

/-- Augmented-`Lp` covariance on a source phase sector, including odd `z`. -/
theorem translateLp_sectorBandLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (σ : Phase) (z x : Lattice) :
    PhaseAugmented.translateLp D p z
        ((B.phaseTranslatedData σ z).sectorBandLp (σ + phaseIncrement z) x p) =
      B.sectorBandLp σ (x + z) p := by
  apply Lp.ext
  filter_upwards [PhaseAugmented.coeFn_translateLp D p z
      ((B.phaseTranslatedData σ z).sectorBandLp (σ + phaseIncrement z) x p),
    B.coeFn_sectorBandLp σ (x + z) p,
    PhaseAugmented.ae_comp (PhaseAugmented.measurePreserving_augTranslate D z)
      ((B.phaseTranslatedData σ z).coeFn_sectorBandLp
        (σ + phaseIncrement z) x p)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (B.sectorValue_phaseTranslatedData_augTranslate σ z x a)

/-- Both source-phase translated representatives on the augmented space. -/
noncomputable def translatedPhaseBandLp (z x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p (law D) :=
  (B.phaseTranslatedData 0 z).sectorBandLp (phaseIncrement z) x p +
    (B.phaseTranslatedData 1 z).sectorBandLp (1 + phaseIncrement z) x p

/-- The original two-phase zero-on-infinite marked band. -/
noncomputable def markedPhaseBandLp (x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p (law D) :=
  B.sectorBandLp 0 x p + B.sectorBandLp 1 x p

/-- Full augmented-`Lp` covariance with source-phase dependence kept explicit. -/
theorem translateLp_translatedPhaseBandLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z x : Lattice) :
    PhaseAugmented.translateLp D p z (B.translatedPhaseBandLp z x p) =
      B.markedPhaseBandLp (x + z) p := by
  unfold translatedPhaseBandLp markedPhaseBandLp
  rw [map_add]
  have h0 := B.translateLp_sectorBandLp p 0 z x
  simp only [zero_add] at h0
  rw [h0, B.translateLp_sectorBandLp p 1 z x]

/-- The two-phase representative evaluates to the literal value at the phase
carried by the augmented environment. -/
lemma coeFn_markedPhaseBandLp (x : Lattice) (p : ℝ≥0∞) :
    B.markedPhaseBandLp x p =ᵐ[law D]
      fun a => (B.phaseValue a.2 x a.1 : ℂ) := by
  unfold markedPhaseBandLp
  filter_upwards [Lp.coeFn_add (B.sectorBandLp 0 x p) (B.sectorBandLp 1 x p),
    B.coeFn_sectorBandLp 0 x p, B.coeFn_sectorBandLp 1 x p]
    with a hadd hzero hone
  rw [hadd]
  simp only [Pi.add_apply, hzero, hone]
  rcases a with ⟨ω, σ⟩
  rcases phase_anchor_eq_zero_or_one σ with rfl | rfl <;>
    simp [sectorValue]

/-- Evaluation of the translated vector also retains the source-phase family. -/
lemma coeFn_translatedPhaseBandLp (z x : Lattice) (p : ℝ≥0∞) :
    B.translatedPhaseBandLp z x p =ᵐ[law D]
      fun a => ((B.phaseTranslatedData (a.2 + phaseIncrement z) z).phaseValue
        a.2 x a.1 : ℂ) := by
  unfold translatedPhaseBandLp
  filter_upwards [Lp.coeFn_add
      ((B.phaseTranslatedData 0 z).sectorBandLp (phaseIncrement z) x p)
      ((B.phaseTranslatedData 1 z).sectorBandLp (1 + phaseIncrement z) x p),
    (B.phaseTranslatedData 0 z).coeFn_sectorBandLp (phaseIncrement z) x p,
    (B.phaseTranslatedData 1 z).coeFn_sectorBandLp (1 + phaseIncrement z) x p]
    with a hadd hzero hone
  rw [hadd]
  simp only [Pi.add_apply, hzero, hone]
  rcases a with ⟨ω, σ⟩
  have htwo : (1 : Phase) + 1 = 0 := by decide
  rcases phase_anchor_eq_zero_or_one (phaseIncrement z) with hi | hi <;>
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl <;>
    simp [sectorValue, hi, htwo]

theorem norm_translatedPhaseBandLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (z x : Lattice) :
    ‖B.translatedPhaseBandLp z x p‖ = ‖B.markedPhaseBandLp (x + z) p‖ := by
  have h := congrArg norm (B.translateLp_translatedPhaseBandLp p z x)
  simpa only [PhaseAugmented.norm_translateLp] using h

end AEActualBandData
end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume ComponentTranslation
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel

noncomputable section

/-- The literal top-valued radius is covariant under even translation.  In
particular `⊤` is transported to `⊤`; no finite real radius is assigned to an
infinite component. -/
theorem componentRadiusTop_normalizedHeight_translate (ω : Environment)
    {z : Lattice} (hz : EvenFace z) (seed : Lattice) :
    componentRadiusTop (normalizedHeight (translate z ω)) seed =
      componentRadiusTop (normalizedHeight ω) (seed + z) := by
  by_cases hC : FiniteComponentAt (seed + z) ω
  · have hCt : FiniteComponentAt seed (translate z ω) :=
      (finiteComponentAt_translate_iff ω hz seed).mpr hC
    rw [componentRadiusTop_of_finite hCt, componentRadiusTop_of_finite hC,
      dualRadius_normalizedHeight_translate ω hz seed hC hCt]
  · have hCt : ¬ FiniteComponentAt seed (translate z ω) := fun ht =>
      hC ((finiteComponentAt_translate_iff ω hz seed).mp ht)
    rw [componentRadiusTop_of_infinite hCt, componentRadiusTop_of_infinite hC]

/-- Stationarity transports an actual polynomial DKKLM radius-tail hypothesis
to the shifted seed, with the same constants and the same top-valued radius.
This theorem assumes the source tail; it does not prove DKKLM. -/
theorem dkklmRadiusTail_shiftedSeed (D : StationaryModel) {z : Lattice}
    (hz : EvenFace z) (seed : Lattice) (C β : ℝ)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) (seed - z)} ≤
        ENNReal.ofReal (C * L ^ (-β)) := by
  intro L hL
  have hrad (η : Environment) :
      componentRadiusTop (normalizedHeight η) (seed - z) =
        componentRadiusTop (normalizedHeight (translate (-z) η)) seed := by
    have h := componentRadiusTop_normalizedHeight_translate
      (translate (-z) η) hz (seed - z)
    simpa only [translate_translate, add_neg_cancel, translate_zero,
      sub_add_cancel] using h
  have hE : {η | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight η) (seed - z)} =
      (translate (-z)) ⁻¹' {η | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight η) seed} := by
    ext η
    change ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight η) (seed - z) ↔
      ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight (translate (-z) η)) seed
    rw [hrad η]
  calc
    D.π {η | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight η) (seed - z)} =
        D.π ((translate (-z)) ⁻¹' {η | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight η) seed}) := congrArg D.π hE
    _ = D.π {η | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight η) seed} :=
      (D.stationary (-z)).measure_preimage
        (measurableSet_componentRadiusTop_gt seed L).nullMeasurableSet
    _ ≤ ENNReal.ofReal (C * L ^ (-β)) := htail L hL

end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume ComponentTranslation
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryModel

noncomputable section

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*}

/-- Forgetting the old all-environment finiteness proof commutes exactly with
shifting seeds.  The two finiteness fields are propositionally irrelevant;
their seeds and scales are definitionally identical. -/
theorem ofActualBandData_shiftedSeeds (D : StationaryModel)
    (A : ActualBandData ι) (z : Lattice) (hz : EvenFace z) :
    (ofActualBandData D A).shiftedSeeds z hz =
      ofActualBandData D (A.shiftedSeeds z hz) := by
  rfl

/-- Forgetting finiteness also commutes with the phase-dependent translated
representative. -/
theorem phaseTranslatedData_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (σ : Phase) (z : Lattice) :
    (ofActualBandData D A).phaseTranslatedData σ z =
      ofActualBandData D (A.phaseTranslatedData σ z) := by
  unfold phaseTranslatedData ActualBandData.phaseTranslatedData
  exact ofActualBandData_shiftedSeeds D A _ _

/-- Exact pointwise preservation of every phase value, not just equality almost
everywhere. -/
theorem phaseValue_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (σ : Phase) (x : Lattice) (ω : Environment) :
    (ofActualBandData D A).phaseValue σ x ω = A.phaseValue σ x ω := by
  unfold phaseValue ActualBandData.phaseValue
  exact value_ofActualBandData D A _ _

/-- Exact pointwise preservation on each augmented phase sector. -/
theorem sectorValue_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (σ : Phase) (x : Lattice) (a : Ω) :
    (ofActualBandData D A).sectorValue σ x a = A.sectorValue σ x a := by
  by_cases h : a.2 = σ
  · simp only [sectorValue, ActualBandData.sectorValue, h, if_true]
    exact phaseValue_ofActualBandData D A σ x a.1
  · simp [sectorValue, ActualBandData.sectorValue, h]

/-- The old and new sector representatives are the same `Lp` vector. -/
theorem sectorBandLp_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (σ : Phase) (x : Lattice) (p : ℝ≥0∞) :
    (ofActualBandData D A).sectorBandLp σ x p =
      A.sectorBandLp D σ x p := by
  apply Lp.ext
  filter_upwards [(ofActualBandData D A).coeFn_sectorBandLp σ x p,
    A.coeFn_sectorBandLp D σ x p] with a hnew hold
  rw [hnew, hold, sectorValue_ofActualBandData D A]

/-- Exact preservation of the two-phase augmented `Lp` representative. -/
theorem markedPhaseBandLp_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (x : Lattice) (p : ℝ≥0∞) :
    (ofActualBandData D A).markedPhaseBandLp x p =
      A.markedPhaseBandLp D x p := by
  unfold markedPhaseBandLp ActualBandData.markedPhaseBandLp
  rw [sectorBandLp_ofActualBandData D A, sectorBandLp_ofActualBandData D A]

/-- Exact preservation of both translated source-phase representatives. -/
theorem translatedPhaseBandLp_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (z x : Lattice) (p : ℝ≥0∞) :
    (ofActualBandData D A).translatedPhaseBandLp z x p =
      A.translatedPhaseBandLp D z x p := by
  unfold translatedPhaseBandLp ActualBandData.translatedPhaseBandLp
  rw [phaseTranslatedData_ofActualBandData D A,
    phaseTranslatedData_ofActualBandData D A,
    sectorBandLp_ofActualBandData D (A.phaseTranslatedData 0 z),
    sectorBandLp_ofActualBandData D (A.phaseTranslatedData 1 z)]

variable {C β : ℝ}

/-- If every original marked seed has the stated actual radius tail, every
shifted marked seed has the same tail.  This is conditional on `htail`. -/
theorem shiftedSeeds_dkklmRadiusTail (B : AEActualBandData D ι)
    (z : Lattice) (hz : EvenFace z)
    (htail : ∀ (i : ι) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) (B.seed i)} ≤
        ENNReal.ofReal (C * L ^ (-β)))
    (i : ι) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω)
      ((B.shiftedSeeds z hz).seed i)} ≤ ENNReal.ofReal (C * L ^ (-β)) := by
  simpa only [shiftedSeeds_seed] using
    dkklmRadiusTail_shiftedSeed D hz (B.seed i) C β (htail i) L hL

/-- Every source-phase representative inherits the same conditional DKKLM
radius-tail bound.  The displacement is even even when `z` itself is odd. -/
theorem phaseTranslatedData_dkklmRadiusTail (B : AEActualBandData D ι)
    (htail : ∀ (i : ι) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) (B.seed i)} ≤
        ENNReal.ofReal (C * L ^ (-β)))
    (σ : Phase) (z : Lattice) (i : ι) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω)
      ((B.phaseTranslatedData σ z).seed i)} ≤
      ENNReal.ofReal (C * L ^ (-β)) := by
  exact B.shiftedSeeds_dkklmRadiusTail
    (ActualBandData.phaseDisplacement σ z)
    (ActualBandData.evenFace_phaseDisplacement σ z) htail i L hL

end AEActualBandData
end
end ComponentBandBridge
end SquareIce
