/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Residuals.RawComponentIntegratedComparison
import SquareIce.Analysis.HeightSpectrum.CumulativeNonperiodicSpectral

/-!
# Cumulative raw/normalized covariance comparison

On a common candidate cylinder, distinct dyadic bands have no surviving
physical-component cross term, even before inverse-multiplicity normalization:
two marks active at different levels cannot lie in one component. Hence all
off-diagonal cumulative covariance errors vanish. The full error at cutoff
`N` is exactly the sum of the same-band multiplicity excesses. This is a
finite-cutoff statement under E3 and almost-sure component finiteness, not a
response-matrix bound or a universal raw/normalized ratio.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open RawComponentConditionalMoments
open CompatibleO1
open SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- Raw cross moments at distinct dyadic levels vanish under the coherent
physical-component sign average. Duplicate marks share a sign coordinate. -/
theorem expect_conditionalRawBand_mul_of_ne {m n : ℕ} (hmn : m ≠ n)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalRawBand (dyadicScale m) s hgood x ε *
        conditionalRawBand (dyadicScale n) s hgood y ε) = 0 := by
  classical
  simp_rw [conditionalRawBand_eq_rawMarkedTerm]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hi : RadiusActiveAt (dyadicScale m) i.1 x ω
  · by_cases hj : RadiusActiveAt (dyadicScale n) j.1 y ω
    · have hc : componentIndex hgood i ≠ componentIndex hgood j := by
        intro hc
        exact physicalComponent_ne_of_dyadic_active hgood hmn i j x y hi hj
          (congrArg Subtype.val hc)
      calc
        (𝔼 ε : physicalComponents s hgood → Bool,
            rawMarkedTerm (dyadicScale m) i.1 x ω *
              ComponentSigns.spin (ε (componentIndex hgood i)) *
              (rawMarkedTerm (dyadicScale n) j.1 y ω *
                ComponentSigns.spin (ε (componentIndex hgood j)))) =
            rawMarkedTerm (dyadicScale m) i.1 x ω *
              rawMarkedTerm (dyadicScale n) j.1 y ω *
              (𝔼 ε : physicalComponents s hgood → Bool,
                ComponentSigns.spin (ε (componentIndex hgood i)) *
                  ComponentSigns.spin (ε (componentIndex hgood j))) := by
          rw [Finset.mul_expect]
          apply Finset.expect_congr rfl
          intro ε _hε
          ring
        _ = 0 := by rw [ComponentSigns.expect_spin_pair, if_neg hc, mul_zero]
    · simp [rawMarkedTerm, hj]
  · simp [rawMarkedTerm, hi]

/-- Integrability of a raw product at two possibly different levels and
phases, with the literal geometric band bounds. -/
theorem integrable_rawPhaseValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) :
    Integrable (fun ω =>
      (AEActualBandData.dyadicBand D hfinite m).phaseValue σ x ω *
        (AEActualBandData.dyadicBand D hfinite n).phaseValue σ y ω) D.π := by
  let B := AEActualBandData.dyadicBand D hfinite m
  let C := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((B.measurable_phaseValue σ x).mul (C.measurable_phaseValue σ y)).aestronglyMeasurable
    (B.sameScaleValueBound * C.sameScaleValueBound)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |B.phaseValue σ x ω * C.phaseValue σ y ω| ≤ _
  rw [abs_mul]
  exact mul_le_mul
    (by simpa only [Real.norm_eq_abs] using B.norm_phaseValue_le σ x ω)
    (by simpa only [Real.norm_eq_abs] using C.norm_phaseValue_le σ y ω)
    (abs_nonneg _) B.sameScaleValueBound_nonneg

/-- Integrability of the corresponding one-copy normalized product. -/
theorem integrable_normalizedPhaseValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) :
    Integrable (fun ω =>
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω) D.π := by
  let B := AEActualBandData.dyadicBand D hfinite m
  let C := AEActualBandData.dyadicBand D hfinite n
  apply Integrable.of_bound
    ((measurable_normalizedPhaseValue B σ x).mul
      (measurable_normalizedPhaseValue C σ y)).aestronglyMeasurable
    (B.sameScaleValueBound * C.sameScaleValueBound)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |normalizedPhaseValue B σ x ω * normalizedPhaseValue C σ y ω| ≤ _
  rw [abs_mul]
  exact mul_le_mul
    (by simpa only [Real.norm_eq_abs] using norm_normalizedPhaseValue_le B σ x ω)
    (by simpa only [Real.norm_eq_abs] using norm_normalizedPhaseValue_le C σ y ω)
    (abs_nonneg _) B.sameScaleValueBound_nonneg

/-- Original raw cross covariance at distinct native levels. -/
theorem integral_originalRawCrossMoment_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, (AEActualBandData.dyadicBand D hfinite m).value x ω *
      (AEActualBandData.dyadicBand D hfinite n).value y ω ∂D.π) = 0 := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite m
  let C := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale m|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalRawBand (dyadicScale m) s h x ε *
      conditionalRawBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (abs_conditionalRawBand_le (dyadicScale m) s h x ε)
      (abs_conditionalRawBand_le (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => B.value x ω * C.value y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    rw [dif_pos hgood]
    dsimp only [F, B, C, s]
    rw [conditionalRawBand_actual_eq_value_left D hfinite m n x y hgood,
      conditionalRawBand_actual_eq_value_right D hfinite m n x y hgood]
  have hprod : Integrable (fun ω => B.value x ω * C.value y ω) D.π := by
    apply Integrable.of_bound
      ((B.measurable_value x).mul (C.measurable_value y)).aestronglyMeasurable
      (B.sameScaleValueBound * C.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |B.value x ω * C.value y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul (B.abs_value_le_sameScaleValueBound x ω)
      (C.abs_value_le_sameScaleValueBound y ω) (abs_nonneg _)
      B.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound Set.univ
    MeasurableSet.univ hint.restrict
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = 0 := by
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      exact expect_conditionalRawBand_mul_of_ne hmn s h x y
    · rw [dif_neg h]
  calc
    (∫ ω, B.value x ω * C.value y ω ∂D.π) =
        ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae hleft_ae.symm
    _ = ∫ ω, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := by
      simpa only [Measure.restrict_univ] using hfair
    _ = 0 := by simp_rw [hright, integral_zero]

/-- The raw cross covariance at either checkerboard phase. -/
theorem integral_originalRawPhaseCrossMoment_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : Phase) (x y : Lattice) :
    (∫ ω, (AEActualBandData.dyadicBand D hfinite m).phaseValue σ x ω *
      (AEActualBandData.dyadicBand D hfinite n).phaseValue σ y ω ∂D.π) = 0 := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    (AEActualBandData.dyadicBand D hfinite m).value (x - z) ω *
      (AEActualBandData.dyadicBand D hfinite n).value (y - z) ω
  have hzero : (∫ ω, f ω ∂D.π) = 0 :=
    integral_originalRawCrossMoment_of_ne S hfinite hmn (x - z) (y - z)
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hzero] at htrans
  simpa only [AEActualBandData.phaseValue, f, z] using htrans

/-- Literal cumulative raw field value through dyadic level `N`. -/
noncomputable def cumulativeRawPhaseValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    (AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω

/-- Literal cumulative one-copy value on the same bands and phase. -/
noncomputable def cumulativeNormalizedPhaseValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω

end

end SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison


namespace SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open RawComponentConditionalMoments
open CompatibleO1
open SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open MeasureTheory ProbabilityTheory Filter Classical

noncomputable section

/-- Same-band raw-minus-normalized covariance error at either phase and
arbitrary ordered pair of faces. -/
theorem integral_originalRawSubNormalizedPhaseSameScaleMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) (x y : Lattice) :
    (∫ ω, ((AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω *
        (AEActualBandData.dyadicBand D hfinite n).phaseValue σ y ω) -
      (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω) ∂D.π) =
      ∫ ω, physicalMultiplicityMomentExcess D hfinite n
        (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    ((AEActualBandData.dyadicBand D hfinite n).value (x - z) ω *
      (AEActualBandData.dyadicBand D hfinite n).value (y - z) ω) -
    (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (x - z) ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (y - z) ω)
  have hbase : (∫ ω, f ω ∂D.π) =
      ∫ ω, physicalMultiplicityMomentExcess D hfinite n (x - z) (y - z) ω ∂D.π := by
    simpa only [Measure.restrict_univ, f] using
      integral_originalRawSubNormalizedSameScaleMoment S hfinite n (x - z) (y - z)
        Set.univ MeasurableSet.univ
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hbase] at htrans
  simpa only [AEActualBandData.phaseValue, normalizedPhaseValue, f, z] using htrans

/-- Products of the literal cumulative raw field are integrable at every
finite cutoff; the finite double sum has integrable band entries. -/
theorem integrable_cumulativeRawPhaseValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x y : Lattice) :
    Integrable (fun ω => cumulativeRawPhaseValue D hfinite N σ x ω *
      cumulativeRawPhaseValue D hfinite N σ y ω) D.π := by
  simp_rw [cumulativeRawPhaseValue, Finset.sum_mul_sum]
  apply integrable_finsetSum
  intro m _hm
  apply integrable_finsetSum
  intro n _hn
  exact integrable_rawPhaseValue_mul D hfinite m n σ x y

/-- The same finite-cutoff integrability for the one-copy field. -/
theorem integrable_cumulativeNormalizedPhaseValue_mul (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x y : Lattice) :
    Integrable (fun ω => cumulativeNormalizedPhaseValue D hfinite N σ x ω *
      cumulativeNormalizedPhaseValue D hfinite N σ y ω) D.π := by
  simp_rw [cumulativeNormalizedPhaseValue, Finset.sum_mul_sum]
  apply integrable_finsetSum
  intro m _hm
  apply integrable_finsetSum
  intro n _hn
  exact integrable_normalizedPhaseValue_mul D hfinite m n σ x y

/-- **Complete cumulative covariance error.** All `m ≠ n` entries are zero for
both fields; each diagonal entry is its explicit multiplicity excess. -/
theorem integral_cumulativeRawSubNormalizedMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x y : Lattice) :
    (∫ ω, (cumulativeRawPhaseValue D hfinite N σ x ω *
        cumulativeRawPhaseValue D hfinite N σ y ω) -
      (cumulativeNormalizedPhaseValue D hfinite N σ x ω *
        cumulativeNormalizedPhaseValue D hfinite N σ y ω) ∂D.π) =
      ∑ m ∈ Finset.range (N + 1),
        ∫ ω, physicalMultiplicityMomentExcess D hfinite m
          (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := by
  classical
  let s := Finset.range (N + 1)
  let r : ℕ → ℕ → Environment → ℝ := fun m n ω =>
    (AEActualBandData.dyadicBand D hfinite m).phaseValue σ x ω *
      (AEActualBandData.dyadicBand D hfinite n).phaseValue σ y ω
  let q : ℕ → ℕ → Environment → ℝ := fun m n ω =>
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
  have hi (m n : ℕ) : Integrable (fun ω => r m n ω - q m n ω) D.π :=
    (integrable_rawPhaseValue_mul D hfinite m n σ x y).sub
      (integrable_normalizedPhaseValue_mul D hfinite m n σ x y)
  calc
    (∫ ω, (cumulativeRawPhaseValue D hfinite N σ x ω *
        cumulativeRawPhaseValue D hfinite N σ y ω) -
      (cumulativeNormalizedPhaseValue D hfinite N σ x ω *
        cumulativeNormalizedPhaseValue D hfinite N σ y ω) ∂D.π) =
        ∫ ω, ∑ m ∈ s, ∑ n ∈ s, (r m n ω - q m n ω) ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [cumulativeRawPhaseValue, cumulativeNormalizedPhaseValue,
        Finset.sum_mul_sum, r, q, s]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Finset.sum_sub_distrib]
    _ = ∑ m ∈ s, ∑ n ∈ s, ∫ ω, (r m n ω - q m n ω) ∂D.π := by
      rw [integral_finsetSum s]
      · apply Finset.sum_congr rfl
        intro m hm
        exact integral_finsetSum s (fun n hn => hi m n)
      · intro m hm
        exact integrable_finsetSum s (fun n hn => hi m n)
    _ = ∑ m ∈ s, ∫ ω, physicalMultiplicityMomentExcess D hfinite m
        (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := by
      apply Finset.sum_congr rfl
      intro m _hm
      calc
        (∑ n ∈ s, ∫ ω, (r m n ω - q m n ω) ∂D.π) =
            ∑ n ∈ s, if n = m then
              ∫ ω, physicalMultiplicityMomentExcess D hfinite m
                (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π else 0 := by
          apply Finset.sum_congr rfl
          intro n _hn
          by_cases hnm : n = m
          · subst n
            rw [if_pos rfl]
            exact integral_originalRawSubNormalizedPhaseSameScaleMoment S hfinite m σ x y
          · rw [if_neg hnm]
            change (∫ ω, ((AEActualBandData.dyadicBand D hfinite m).phaseValue σ x ω *
                (AEActualBandData.dyadicBand D hfinite n).phaseValue σ y ω) -
              (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
                normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω) ∂D.π) = 0
            rw [integral_sub (integrable_rawPhaseValue_mul D hfinite m n σ x y)
              (integrable_normalizedPhaseValue_mul D hfinite m n σ x y),
              integral_originalRawPhaseCrossMoment_of_ne S hfinite (Ne.symm hnm) σ x y,
              S.integral_originalPhaseCrossMoment_of_ne hfinite (Ne.symm hnm) σ x y,
              sub_self]
        _ = ∫ ω, physicalMultiplicityMomentExcess D hfinite m
            (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := by simp [_hm]
    _ = ∑ m ∈ Finset.range (N + 1),
        ∫ ω, physicalMultiplicityMomentExcess D hfinite m
          (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := rfl

/-- Difference of the two integrated cumulative covariance kernels. -/
theorem integral_cumulativeRawMoment_sub_integral_cumulativeNormalizedMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x y : Lattice) :
    (∫ ω, cumulativeRawPhaseValue D hfinite N σ x ω *
        cumulativeRawPhaseValue D hfinite N σ y ω ∂D.π) -
      (∫ ω, cumulativeNormalizedPhaseValue D hfinite N σ x ω *
        cumulativeNormalizedPhaseValue D hfinite N σ y ω ∂D.π) =
      ∑ m ∈ Finset.range (N + 1),
        ∫ ω, physicalMultiplicityMomentExcess D hfinite m
          (x - phaseAnchor σ) (y - phaseAnchor σ) ω ∂D.π := by
  rw [← integral_sub (integrable_cumulativeRawPhaseValue_mul D hfinite N σ x y)
    (integrable_cumulativeNormalizedPhaseValue_mul D hfinite N σ x y)]
  exact integral_cumulativeRawSubNormalizedMoment S hfinite N σ x y

/-- Raw cumulative second moments dominate one-copy cumulative second moments
at every finite cutoff and phase. No cross-band term is discarded. -/
theorem integral_cumulativeNormalizedSecondMoment_le_raw
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (∫ ω, (cumulativeNormalizedPhaseValue D hfinite N σ x ω) ^ 2 ∂D.π) ≤
      ∫ ω, (cumulativeRawPhaseValue D hfinite N σ x ω) ^ 2 ∂D.π := by
  have hd := integral_cumulativeRawMoment_sub_integral_cumulativeNormalizedMoment
    S hfinite N σ x x
  have he : 0 ≤ ∑ m ∈ Finset.range (N + 1),
      ∫ ω, physicalMultiplicityMomentExcess D hfinite m
        (x - phaseAnchor σ) (x - phaseAnchor σ) ω ∂D.π := by
    apply Finset.sum_nonneg
    intro m _hm
    exact integral_nonneg_of_ae
      (ae_physicalMultiplicityMomentExcess_self_nonneg D hfinite m (x - phaseAnchor σ))
  simp only [pow_two] at hd ⊢
  linarith

end

end SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison


namespace SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open RawComponentConditionalMoments
open CompatibleO1
open SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open MeasureTheory ProbabilityTheory Filter Classical

noncomputable section

/-- The raw cumulative values package as a bounded covariant field on the
canonical independent checkerboard phase, using the actual saturated dyadic
fields rather than a replacement carrier. -/
noncomputable def cumulativeRawPhaseField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) : SaturatedActualPhase.BoundedCovariantPhaseFaceField where
  toFun σ ω x := ∑ n ∈ Finset.range (N + 1),
    (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).toFun σ ω x
  measurable_toFun σ x := by
    apply Finset.measurable_sum
    intro n _hn
    exact (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).measurable_toFun σ x
  bound := ∑ n ∈ Finset.range (N + 1),
    (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).bound
  norm_le σ ω x := by
    calc
      ‖∑ n ∈ Finset.range (N + 1),
          (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).toFun σ ω x‖ ≤
        ∑ n ∈ Finset.range (N + 1),
          ‖(SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).toFun σ ω x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (N + 1),
          (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).bound := by
        apply Finset.sum_le_sum
        intro n _hn
        exact (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).norm_le σ ω x
  covariant σ z ω x := by
    apply Finset.sum_congr rfl
    intro n _hn
    exact (SaturatedActualPhase.Fields.dyadicPhaseField D hfinite n).covariant σ z ω x

/-- Evaluation of the canonical raw cumulative field. -/
@[simp] theorem cumulativeRawPhaseField_apply (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (ω : Environment) (x : Lattice) :
    (cumulativeRawPhaseField D hfinite N).toFun σ ω x =
      cumulativeRawPhaseValue D hfinite N σ x ω := rfl

/-- The one-copy values are definitionally the pre-existing canonical
cumulative normalized phase field, not a second normalized construction. -/
theorem cumulativeNormalizedPhaseValue_eq_canonical (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (ω : Environment) (x : Lattice) :
    cumulativeNormalizedPhaseValue D hfinite N σ x ω =
      (SquareIce.Analysis.CumulativeNonperiodicSpectral.cumulativeNormalizedPhaseField
        D hfinite N).toFun σ ω x := rfl

end

end SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
