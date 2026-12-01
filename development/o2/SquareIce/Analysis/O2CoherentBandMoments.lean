import SquareIce.Analysis.CumulativePhysicalCovarianceRange
import SquareIce.Components.ActualNormalizedHigherBandMoments
import SquareIce.Components.CoherentE3Consumer

/-!
# O2: coherent physical-component moment and covariance transport

The legacy unrestricted sign law is not a valid premise for the intended
square-ice measure (see ActualE3Obstruction). The repaired interface is
CoherentConsumer.CoherentE3Input. Adapt the already audited phase transport
and higher moment proof by checking coherence of the actual observable.
The deterministic support and grouped Khintchine estimates are unchanged.
Pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.O2CoherentBandMoments

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange

noncomputable section

theorem coherent_integral_originalSameBandMoment_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) {x y : Lattice} (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) = 0 := by
  rw [CoherentConsumer.integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite n n x y]
  exact integral_eq_zero_of_ae
    (ae_originalUnsignedCrossKernel_dyadic_eq_zero_of_lInfinityDist
      D hfinite n hxy)

private lemma lInfinityDist_sub_right (x y z : Lattice) :
    lInfinityDist (x - z) (y - z) = lInfinityDist x y := by
  simp [lInfinityDist, sub_eq_add_neg]

/-- The same-band covariance range at either literal checkerboard phase. -/
theorem coherent_integral_originalPhaseSameBandMoment_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) {x y : Lattice}
    (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
        ∂D.π) = 0 := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (x - z) ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (y - z) ω
  have hzero : (∫ ω, f ω ∂D.π) = 0 := by
    apply coherent_integral_originalSameBandMoment_eq_zero_of_lInfinityDist S hfinite n
    rw [lInfinityDist_sub_right]
    exact hxy
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π := by
    exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hzero] at htrans
  simpa only [normalizedPhaseValue, f, z] using htrans

private lemma coeFn_translate_dyadicObservable'
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite n) =ᵐ[law D]
      fun a => (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 z a.1 : ℂ) := by
  exact translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite n) z

/-- Augmented same-band covariance at arbitrary translates. -/
theorem coherent_inner_translate_dyadic_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) {z w : Lattice} (hzw : (2 : ℝ) ^ n ≤ lInfinityDist z w) :
    ⟪PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite n),
      PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n)⟫_ℂ = 0 := by
  let r : PhaseAugmented.Ω → ℝ := fun a =>
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) a.2 z a.1 *
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) a.2 w a.1
  have hrep :
      (fun a => ⟪(PhaseAugmented.translateLp D 2 z
          (dyadicObservable D hfinite n)) a,
        (PhaseAugmented.translateLp D 2 w
          (dyadicObservable D hfinite n)) a⟫_ℂ) =ᵐ[law D]
        fun a => (r a : ℂ) := by
    filter_upwards [coeFn_translate_dyadicObservable' D hfinite n z,
      coeFn_translate_dyadicObservable' D hfinite n w] with a hz hw
    rw [hz, hw]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp : Integrable (fun a => (r a : ℂ)) (law D) :=
    (L2.integrable_inner (𝕜 := ℂ)
      (PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite n))
      (PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n))).congr hrep
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp]
  have hphase (σ : Phase) : (∫ ω, (r (ω, σ) : ℂ) ∂D.π) = 0 := by
    rw [show (fun ω => (r (ω, σ) : ℂ)) = fun ω =>
      ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ)
      from rfl]
    calc
      (∫ ω, ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ)
          ∂D.π) =
          ((∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ z ω *
            normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω
            ∂D.π : ℝ) : ℂ) := integral_ofReal
      _ = 0 := by
        rw [coherent_integral_originalPhaseSameBandMoment_eq_zero_of_lInfinityDist
          S hfinite n σ hzw]
        rfl
  simp_rw [hphase, integral_zero]


theorem coherent_integral_originalPhaseCrossMoment_of_ne
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : Phase) (x y : Lattice) :
    (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
        ∂D.π) = 0 := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m)
        (x - z) ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (y - z) ω
  have hzero : (∫ ω, f ω ∂D.π) = 0 :=
    CoherentConsumer.integral_originalCrossMoment_of_ne_of_unsignedKernel
      S hfinite hmn (x - z) (y - z)
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hzero] at htrans
  simpa only [normalizedPhaseValue, f, z] using htrans


theorem coherent_inner_translate_dyadic_eq_zero_of_ne
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (z w : Lattice) :
    ⟪PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite m),
      PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n)⟫_ℂ = 0 := by
  let r : PhaseAugmented.Ω → ℝ := fun a =>
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) a.2 z a.1 *
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) a.2 w a.1
  have hrep :
      (fun a => ⟪(PhaseAugmented.translateLp D 2 z
          (dyadicObservable D hfinite m)) a,
        (PhaseAugmented.translateLp D 2 w
          (dyadicObservable D hfinite n)) a⟫_ℂ) =ᵐ[law D]
        fun a => (r a : ℂ) := by
    filter_upwards [coeFn_translate_dyadicObservable' D hfinite m z,
      coeFn_translate_dyadicObservable' D hfinite n w] with a hm hn
    rw [hm, hn]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp : Integrable (fun a => (r a : ℂ)) (law D) :=
    (L2.integrable_inner (𝕜 := ℂ)
      (PhaseAugmented.translateLp D 2 z (dyadicObservable D hfinite m))
      (PhaseAugmented.translateLp D 2 w (dyadicObservable D hfinite n))).congr hrep
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp]
  have hphase (σ : Phase) : (∫ ω, (r (ω, σ) : ℂ) ∂D.π) = 0 := by
    rw [show (fun ω => (r (ω, σ) : ℂ)) = fun ω =>
      ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ)
      from rfl]
    calc
      (∫ ω, ((normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω : ℝ) : ℂ) ∂D.π) =
          ((∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ z ω *
            normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ w ω ∂D.π : ℝ) : ℂ) :=
        integral_ofReal
      _ = 0 := by rw [coherent_integral_originalPhaseCrossMoment_of_ne S hfinite hmn σ z w]; rfl
  simp_rw [hphase, integral_zero]


theorem coherent_integral_originalEvenMoment_add_two_le
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (p j : ℕ) (x : Lattice) :
    0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite (j + 2)) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
  classical
  let n := j + 2
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x x
  let C := (s.card : ℝ) * (2 * |dyadicScale n|)
  let K := C ^ (2 * p)
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale n) s h x ε ^ (2 * p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul, C] using pow_le_pow_left₀ (abs_nonneg _)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h x ε) (2 * p)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite n n x x hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => (AEActualBandData.normalizedValue B x ω) ^ (2 * p) := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω =>
      (AEActualBandData.normalizedValue B x ω) ^ (2 * p)) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).pow_const
        (2 * p)).aestronglyMeasurable (B.sameScaleValueBound ^ (2 * p))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
    simpa only [BandMoments.abs_pow_two_mul] using pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) (2 * p)
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hcoherent : SelectedFieldCoherent F := by
    intro ω ζ hω hζ hgeom ε
    dsimp only [F]
    exact congrArg (fun v : ℝ => v ^ (2 * p))
      (selectedFieldCoherent_conditionalNormalizedBand (dyadicScale n) s x
        hω hζ hgeom ε)
  let G : SelectedSignObservable s K := ⟨F, hbound, hcoherent⟩
  have hfair := S.fair_sign_observable s K G Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  change (∫ ω, if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0 ∂D.π) =
    ∫ ω, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0 ∂D.π at hfair
  have hsource := ae_physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
    D hfinite j x
  have hright_le (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ≤
      (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood, physicalSameScaleMoment_of_good D hfinite n x x hgood]
      exact expect_conditionalNormalizedBand_pow_two_mul_le
        (dyadicScale n) s hgood x p
    · rw [dif_neg hgood]
      unfold physicalSameScaleMoment
      dsimp only [s] at hgood ⊢
      rw [dif_neg hgood]
      positivity
  have hright_nonneg (ω : Environment) : 0 ≤
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact Finset.expect_nonneg (fun ε _ => Even.pow_nonneg ⟨p, by omega⟩ _)
    · rw [dif_neg hgood]
  have hright_int : Integrable (fun ω => (ComponentSigns.oddDF p : ℝ) *
      (physicalSameScaleMoment D hfinite n x x ω) ^ p) D.π := by
    apply Integrable.congr
      ((integrable_sourceDyadicEnergy_pow D E hcross x (j + 1) p).const_mul
        (ComponentSigns.oddDF p : ℝ))
    filter_upwards [hsource] with ω hω
    change (ComponentSigns.oddDF p : ℝ) *
      (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p = _
    dsimp only [n]
    rw [hω]
  have hmoment : (∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π) =
      ∫ ω, (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) ∂D.π := by
    calc
      _ = ∫ ω, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π := integral_congr_ae hleft_ae.symm
      _ = _ := hfair
  have hzero : 0 ≤ ∫ ω, (AEActualBandData.normalizedValue B x ω) ^ (2 * p) ∂D.π :=
    integral_nonneg (fun ω => Even.pow_nonneg ⟨p, by omega⟩ _)
  refine ⟨hzero, ?_⟩
  rw [hmoment]
  calc
    _ ≤ ∫ ω, (ComponentSigns.oddDF p : ℝ) *
        (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hright_nonneg) hright_int
        (ae_of_all _ hright_le)
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (physicalSameScaleMoment D hfinite n x x ω) ^ p ∂D.π :=
      integral_const_mul _ _
    _ = (ComponentSigns.oddDF p : ℝ) *
        ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ∂D.π := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hsource] with ω hω
      rw [hω]


/-- The E5 source-energy moment bound becomes a uniform bound on every actual
positive native band moment, with the explicit Khintchine factor. -/
theorem coherent_exists_uniform_originalEvenMoment_add_two_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) (j + 2))
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross p
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨(ComponentSigns.oddDF p : ℝ) * Cs,
    mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos p) hCs, fun x j => ?_⟩
  have hmain := coherent_integral_originalEvenMoment_add_two_le D E hcross S hfinite p j x
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hsource x (j + 1)) (by positivity)

theorem coherent_exists_uniform_originalEvenMoment_allLevels_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (n : ℕ) (x : Lattice),
      0 ≤ (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ∧
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω) ^ (2 * p) ∂D.π) ≤ Cp := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨Cs, hCs, hbound⟩ := coherent_exists_uniform_originalEvenMoment_add_two_bound
    D E hradius hcross S p
  let K0 := (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound ^ (2 * p)
  let K1 := (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound ^ (2 * p)
  have hK0 : 0 ≤ K0 := by
    dsimp only [K0]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 0).sameScaleValueBound_nonneg _
  have hK1 : 0 ≤ K1 := by
    dsimp only [K1]
    exact pow_nonneg (AEActualBandData.dyadicBand D hfinite 1).sameScaleValueBound_nonneg _
  refine ⟨K0 + K1 + Cs, by positivity, fun n x => ?_⟩
  rcases n with _ | _ | j
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 0 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := integral_originalEvenMoment_le_sameScaleValueBound_pow D hfinite 1 p x
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩
  · have h := hbound x j
    exact ⟨h.1, h.2.trans (by dsimp only [K0, K1, hfinite]; linarith)⟩


end
end SquareIce.Analysis.O2CoherentBandMoments
