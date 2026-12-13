/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Moments.RawComponentConditionalMoments

/-!
# Integrated raw-minus-normalized dyadic comparison

The physical-component E3 interface is applied directly to the difference of
raw and normalized band products. This identifies the original-law integrated
error with the explicit multiplicity excess, without treating raw and
normalized values as equal and without an unconditional multiplicity bound.
At coincident faces the excess is nonnegative almost surely, giving the exact
second-moment comparison and its checkerboard-phase transport.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RawComponentConditionalMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open CompatibleO1
open SquareIce.TorusLimit

noncomputable section

/-- The multiplicity moment error on the common native candidate cylinder. -/
noncomputable def physicalMultiplicityMomentExcess (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (ω : Environment) : ℝ :=
  let s := commonDyadicCylinder D hfinite n n x y
  if h : GoodSeeds s ω then rawMomentExcess (dyadicScale n) s h x y else 0

lemma physicalMultiplicityMomentExcess_of_good (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x y) ω) :
    physicalMultiplicityMomentExcess D hfinite n x y ω =
      rawMomentExcess (dyadicScale n) (commonDyadicCylinder D hfinite n n x y) hgood x y := by
  unfold physicalMultiplicityMomentExcess
  dsimp only
  rw [dif_pos hgood]

/-- The raw-minus-normalized grouped moment is exactly the physical
multiplicity excess, including off the good event where all three vanish. -/
theorem rawPhysicalSameScaleMoment_sub_physicalSameScaleMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (ω : Environment) :
    rawPhysicalSameScaleMoment D hfinite n x y ω -
      physicalSameScaleMoment D hfinite n x y ω =
    physicalMultiplicityMomentExcess D hfinite n x y ω := by
  classical
  by_cases hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x y) ω
  · rw [rawPhysicalSameScaleMoment_of_good D hfinite n x y hgood,
      physicalSameScaleMoment_of_good D hfinite n x y hgood,
      physicalMultiplicityMomentExcess_of_good D hfinite n x y hgood]
    exact rawComponentMoment_sub_componentMoment (dyadicScale n) _ hgood x y
  · unfold rawPhysicalSameScaleMoment physicalSameScaleMoment
      physicalMultiplicityMomentExcess
    dsimp only
    rw [dif_neg hgood, dif_neg hgood, dif_neg hgood, sub_zero]

/-- The literal raw native product is integrable by its deterministic band
bound, independently of any component-sign hypothesis. -/
theorem integrable_nativeRawValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) :
    Integrable (fun ω =>
      (AEActualBandData.dyadicBand D hfinite n).value x ω *
      (AEActualBandData.dyadicBand D hfinite n).value y ω) D.π := by
  let B := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((B.measurable_value x).mul (B.measurable_value y)).aestronglyMeasurable
    (B.sameScaleValueBound * B.sameScaleValueBound)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |B.value x ω * B.value y ω| ≤ _
  rw [abs_mul]
  exact mul_le_mul (B.abs_value_le_sameScaleValueBound x ω)
    (B.abs_value_le_sameScaleValueBound y ω) (abs_nonneg _)
    B.sameScaleValueBound_nonneg

/-- The normalized native product is likewise integrable with the exact same
geometric cardinality-times-radius bound. -/
theorem integrable_nativeNormalizedValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) :
    Integrable (fun ω =>
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω) D.π := by
  let B := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((AEActualBandData.measurable_normalizedValue B x).mul
      (AEActualBandData.measurable_normalizedValue B y)).aestronglyMeasurable
    (B.sameScaleValueBound * B.sameScaleValueBound)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |AEActualBandData.normalizedValue B x ω *
    AEActualBandData.normalizedValue B y ω| ≤ _
  rw [abs_mul]
  exact mul_le_mul
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω)
    (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B y ω)
    (abs_nonneg _) B.sameScaleValueBound_nonneg

/-- **Integrated exact raw/normalized error at arbitrary faces.** E3 is an
explicit premise and the sign average is over physical components, not marks. -/
theorem integral_originalRawSubNormalizedSameScaleMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    (∫ ω in A,
        ((AEActualBandData.dyadicBand D hfinite n).value x ω *
          (AEActualBandData.dyadicBand D hfinite n).value y ω) -
        (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω *
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω)
        ∂D.π) =
      ∫ ω in A, physicalMultiplicityMomentExcess D hfinite n x y ω ∂D.π := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x y
  let Kr := (s.card : ℝ) * (2 * |dyadicScale n|)
  let K := Kr * Kr + Kr * Kr
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalRawBand (dyadicScale n) s h x ε *
      conditionalRawBand (dyadicScale n) s h y ε -
      conditionalNormalizedBand (dyadicScale n) s h x ε *
        conditionalNormalizedBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    calc
      |conditionalRawBand (dyadicScale n) s h x ε *
          conditionalRawBand (dyadicScale n) s h y ε -
          conditionalNormalizedBand (dyadicScale n) s h x ε *
            conditionalNormalizedBand (dyadicScale n) s h y ε| ≤
          |conditionalRawBand (dyadicScale n) s h x ε *
            conditionalRawBand (dyadicScale n) s h y ε| +
          |conditionalNormalizedBand (dyadicScale n) s h x ε *
            conditionalNormalizedBand (dyadicScale n) s h y ε| := abs_sub _ _
      _ ≤ Kr * Kr + Kr * Kr := by
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul (abs_conditionalRawBand_le (dyadicScale n) s h x ε)
            (abs_conditionalRawBand_le (dyadicScale n) s h y ε)
            (abs_nonneg _) (by dsimp only [Kr]; positivity)
        · rw [abs_mul]
          exact mul_le_mul
            (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
              (dyadicScale n) s h x ε)
            (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
              (dyadicScale n) s h y ε)
            (abs_nonneg _) (by dsimp only [Kr]; positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        B.value x ω * B.value y ω -
          AEActualBandData.normalizedValue B x ω *
            AEActualBandData.normalizedValue B y ω := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalRawBand_actual_eq_value_left D hfinite n n x y hgood,
      conditionalRawBand_actual_eq_value_right D hfinite n n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_left D hfinite n n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right D hfinite n n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π] fun ω =>
      B.value x ω * B.value y ω -
        AEActualBandData.normalizedValue B x ω *
          AEActualBandData.normalizedValue B y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => B.value x ω * B.value y ω -
      AEActualBandData.normalizedValue B x ω *
        AEActualBandData.normalizedValue B y ω) D.π :=
    (integrable_nativeRawValue_mul D hfinite n x y).sub
      (integrable_nativeNormalizedValue_mul D hfinite n x y)
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound A hA hint.restrict
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = physicalMultiplicityMomentExcess D hfinite n x y ω := by
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      dsimp only [F]
      rw [Finset.expect_sub_distrib, expect_conditionalRawBand_mul,
        expect_conditionalNormalizedBand_mul,
        ← rawPhysicalSameScaleMoment_of_good D hfinite n x y h,
        ← physicalSameScaleMoment_of_good D hfinite n x y h,
        rawPhysicalSameScaleMoment_sub_physicalSameScaleMoment]
    · rw [dif_neg h]
      unfold physicalMultiplicityMomentExcess
      dsimp only [s] at h ⊢
      rw [dif_neg h]
  calc
    (∫ ω in A, B.value x ω * B.value y ω -
        AEActualBandData.normalizedValue B x ω *
          AEActualBandData.normalizedValue B y ω ∂D.π) =
        ∫ ω in A, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae (ae_restrict_of_ae hleft_ae.symm)
    _ = ∫ ω in A, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := hfair
    _ = ∫ ω in A, physicalMultiplicityMomentExcess D hfinite n x y ω ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ hright

/-- Full-measure square form of the exact integrated error. -/
theorem integral_originalRawSubNormalizedSecondMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (((AEActualBandData.dyadicBand D hfinite n).value x ω) ^ 2 -
      (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2)
      ∂D.π) =
    ∫ ω, physicalMultiplicityMomentExcess D hfinite n x x ω ∂D.π := by
  simpa only [Measure.restrict_univ, pow_two] using
    integral_originalRawSubNormalizedSameScaleMoment S hfinite n x x
      Set.univ MeasurableSet.univ

/-- Almost surely the integrated error kernel is nonnegative at coincident
faces. -/
theorem ae_physicalMultiplicityMomentExcess_self_nonneg (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, 0 ≤ physicalMultiplicityMomentExcess D hfinite n x x ω := by
  filter_upwards [ae_goodSeeds D hfinite (commonDyadicCylinder D hfinite n n x x)]
    with ω hgood
  rw [physicalMultiplicityMomentExcess_of_good D hfinite n x x hgood]
  exact rawMomentExcess_self_nonneg (dyadicScale n) _ hgood x

/-- Raw original second moments dominate normalized original second moments;
E3 and almost sure finiteness are the only statistical premises. -/
theorem integral_originalNormalizedSecondMoment_le_raw
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤
    ∫ ω, ((AEActualBandData.dyadicBand D hfinite n).value x ω) ^ 2 ∂D.π := by
  have hd := integral_originalRawSubNormalizedSecondMoment S hfinite n x
  have hr := (integrable_nativeRawValue_mul D hfinite n x x)
  have hn := (integrable_nativeNormalizedValue_mul D hfinite n x x)
  simp only [pow_two] at hd
  rw [integral_sub hr hn] at hd
  have he : 0 ≤ ∫ ω, physicalMultiplicityMomentExcess D hfinite n x x ω ∂D.π :=
    integral_nonneg_of_ae (ae_physicalMultiplicityMomentExcess_self_nonneg D hfinite n x)
  simp only [pow_two]
  linarith

/-- The exact error transported to either checkerboard phase by stationarity. -/
theorem integral_originalRawSubNormalizedPhaseSecondMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) :
    (∫ ω, (((AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω) ^ 2 -
      (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω) ^ 2) ∂D.π) =
      ∫ ω, physicalMultiplicityMomentExcess D hfinite n
        (x - phaseAnchor σ) (x - phaseAnchor σ) ω ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    ((AEActualBandData.dyadicBand D hfinite n).value (x - z) ω) ^ 2 -
      (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (x - z) ω) ^ 2
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [integral_originalRawSubNormalizedSecondMoment S hfinite n (x - z)] at htrans
  simpa only [AEActualBandData.phaseValue, normalizedPhaseValue, f, z] using htrans

/-- Phase second moments inherit the same raw/normalized ordering. -/
theorem integral_originalNormalizedPhaseSecondMoment_le_raw
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) :
    (∫ ω, (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω) ^ 2 ∂D.π) ≤
    ∫ ω, ((AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω) ^ 2 ∂D.π := by
  let z := phaseAnchor σ
  have hr : (∫ ω, ((AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω) ^ 2 ∂D.π) =
      ∫ ω, ((AEActualBandData.dyadicBand D hfinite n).value (x - z) ω) ^ 2 ∂D.π := by
    let fr : Environment → ℝ := fun ω =>
      ((AEActualBandData.dyadicBand D hfinite n).value (x - z) ω) ^ 2
    have ht : (∫ ω, fr (translate z ω) ∂D.π) = ∫ ω, fr ω ∂D.π :=
      MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) fr
    simpa only [AEActualBandData.phaseValue, fr, z] using ht
  have hn : (∫ ω, (normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x ω) ^ 2 ∂D.π) =
      ∫ ω, (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (x - z) ω) ^ 2 ∂D.π := by
    let fn : Environment → ℝ := fun ω =>
      (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (x - z) ω) ^ 2
    have ht : (∫ ω, fn (translate z ω) ∂D.π) = ∫ ω, fn ω ∂D.π :=
      MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) fn
    simpa only [normalizedPhaseValue, fn, z] using ht
  rw [hr, hn]
  exact integral_originalNormalizedSecondMoment_le_raw S hfinite n (x - z)

end
end SquareIce.ComponentBandBridge.RawComponentConditionalMoments
