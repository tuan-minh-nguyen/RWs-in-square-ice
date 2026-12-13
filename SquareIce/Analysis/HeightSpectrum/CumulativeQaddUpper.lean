import SquareIce.Analysis.HeightSpectrum.CumulativePhysicalOrthogonality
import SquareIce.Components.Moments.ActualNormalizedHigherBandMoments

/-!
# Logarithmic transverse upper bound for actual signed dyadic intervals

The cumulative observable is differenced at two native dyadic radii.  Physical
E3 gives orthogonality in every supplied finite periodic Fourier resolution,
so its transverse energy is the sum of the energies of the literal component
bands in the interval.  The multiplier is nonnegative and at most four away
from its zero-gradient modes.  Hence the energy is bounded by four times the
sum of the band masses, with every periodic zero atom retained in the proof.

The band masses are not spectral assumptions.  They are computed on the two
stationary checkerboard anchors and bounded by the original fixed-phase
component moments.  E5 source-energy estimates and the deterministic first
two envelopes therefore give a uniform per-level estimate.  The final bound
is logarithmic in the ratio of the two dyadic radii.

No nonperiodic spectral measure is constructed.  Arbitrary real radii and the
lower transverse-energy estimate are outside this module.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeQaddUpper

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod

noncomputable section

private lemma coeFn_dyadicObservable_zero
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) :
    dyadicObservable D hfinite n =ᵐ[law D]
      fun a => (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 0 a.1 : ℂ) := by
  have h := translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite n) 0
  rw [PhaseAugmented.translateLp_zero] at h
  exact h

/-- The augmented squared norm of a native band is its phase-averaged point
second moment.  This is an `L²` computation, not a spectral-mass premise. -/
theorem dyadic_norm_sq_eq_phasePointIntegral
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) :
    ‖dyadicObservable D hfinite n‖ ^ 2 =
      ∫ a, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 0 a.1 ^ 2 ∂law D := by
  let V := dyadicObservable D hfinite n
  let B := AEActualBandData.dyadicBand D hfinite n
  have hcoe : (fun a : PhaseAugmented.Ω => inner ℂ (V a) (V a)) =ᵐ[law D]
      fun a => ((normalizedPhaseValue B a.2 0 a.1 ^ 2 : ℝ) : ℂ) := by
    filter_upwards [coeFn_dyadicObservable_zero D hfinite n] with a ha
    dsimp only [V, B] at ha ⊢
    rw [ha]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    norm_cast
    ring
  calc
    ‖dyadicObservable D hfinite n‖ ^ 2 = re ⟪V, V⟫_ℂ :=
      (inner_self_eq_norm_sq V).symm
    _ = re (∫ a, inner ℂ (V a) (V a) ∂law D) := by
      rw [MeasureTheory.L2.inner_def]
    _ = re (∫ a, ((normalizedPhaseValue B a.2 0 a.1 ^ 2 : ℝ) : ℂ) ∂law D) :=
      congrArg re (integral_congr_ae hcoe)
    _ = re (((∫ a, normalizedPhaseValue B a.2 0 a.1 ^ 2 ∂law D : ℝ) : ℂ)) :=
      congrArg re (integral_ofReal (μ := law D)
        (f := fun a => normalizedPhaseValue B a.2 0 a.1 ^ 2))
    _ = ∫ a, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 0 a.1 ^ 2 ∂law D := RCLike.ofReal_re _

private lemma measurable_normalizedPhaseValue_augmented
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex) (x : Lattice) :
    Measurable (fun a : PhaseAugmented.Ω => normalizedPhaseValue B a.2 x a.1) := by
  let f : PhaseAugmented.Ω → ℝ := fun a => if a.2 = 0 then
    AEActualBandData.normalizedValue B x a.1 else
    AEActualBandData.normalizedValue B (x - phaseOneAnchor)
      (SquareIce.translate phaseOneAnchor a.1)
  have hs : MeasurableSet {a : PhaseAugmented.Ω | a.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have h0 : Measurable (fun a : PhaseAugmented.Ω =>
      AEActualBandData.normalizedValue B x a.1) :=
    (AEActualBandData.measurable_normalizedValue B x).comp measurable_fst
  have h1 : Measurable (fun a : PhaseAugmented.Ω =>
      AEActualBandData.normalizedValue B (x - phaseOneAnchor)
        (SquareIce.translate phaseOneAnchor a.1)) :=
    (AEActualBandData.measurable_normalizedValue B (x - phaseOneAnchor)).comp
      ((SquareIce.InfiniteVolume.measurable_translate phaseOneAnchor).comp measurable_fst)
  have hf : Measurable f := Measurable.ite hs h0 h1
  have heq : (fun a : PhaseAugmented.Ω => normalizedPhaseValue B a.2 x a.1) = f := by
    funext a
    rcases phase_anchor_eq_zero_or_one a.2 with h | h
    · simp [f, h, normalizedPhaseValue_zero]
    · simp [f, h, normalizedPhaseValue_one]
  rw [heq]
  exact hf

private lemma integrable_normalizedPhaseValue_sq_augmented
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex) (x : Lattice) :
    Integrable (fun a : PhaseAugmented.Ω => normalizedPhaseValue B a.2 x a.1 ^ 2)
      (law D) := by
  have hmem : MemLp (fun a : PhaseAugmented.Ω =>
      normalizedPhaseValue B a.2 x a.1) 2 (law D) := by
    apply MemLp.of_bound (measurable_normalizedPhaseValue_augmented B x).aestronglyMeasurable
      B.sameScaleValueBound
    exact ae_of_all _ (fun a => norm_normalizedPhaseValue_le B a.2 x a.1)
  exact hmem.integrable_sq

private lemma integral_phaseLaw_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

private lemma integral_phasePoint_eq_average
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) :
    (∫ a, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        a.2 0 a.1 ^ 2 ∂law D) =
      ((∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
          0 0 ω ^ 2 ∂D.π) +
        (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
          1 0 ω ^ 2 ∂D.π)) / 2 := by
  let B := AEActualBandData.dyadicBand D hfinite n
  rw [integral_prod_symm _ (integrable_normalizedPhaseValue_sq_augmented B 0),
    integral_phaseLaw_average]

private lemma integral_normalizedPhaseValue_sq_eq_original
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) :
    (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n)
        σ 0 ω ^ 2 ∂D.π) =
      ∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor σ) ω ^ 2 ∂D.π := by
  exact MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
    (D.stationary (phaseAnchor σ))
    (fun ω => AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor σ) ω ^ 2)

/-- Exact stationary two-anchor mass formula for the augmented native band. -/
theorem dyadic_norm_sq_eq_originalPhaseAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) :
    ‖dyadicObservable D hfinite n‖ ^ 2 =
      ((∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor 0) ω ^ 2 ∂D.π) +
        (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor 1) ω ^ 2 ∂D.π)) / 2 := by
  rw [dyadic_norm_sq_eq_phasePointIntegral, integral_phasePoint_eq_average,
    integral_normalizedPhaseValue_sq_eq_original,
    integral_normalizedPhaseValue_sq_eq_original]

/-- A uniform original-point second-moment bound at both checkerboard anchors
is exactly the input needed to bound the augmented band mass. -/
theorem dyadic_norm_sq_le_of_originalSecondMoment_bound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) {K : ℝ}
    (hbound : ∀ x : Lattice,
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω ^ 2 ∂D.π) ≤ K) :
    ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K := by
  rw [dyadic_norm_sq_eq_originalPhaseAverage]
  have h0 := hbound (0 - phaseAnchor (0 : Phase))
  have h1 := hbound (0 - phaseAnchor (1 : Phase))
  have h0nonneg : 0 ≤ ∫ ω, AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor 0) ω ^ 2 ∂D.π :=
    integral_nonneg (fun ω => sq_nonneg _)
  have h1nonneg : 0 ≤ ∫ ω, AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) (0 - phaseAnchor 1) ω ^ 2 ∂D.π :=
    integral_nonneg (fun ω => sq_nonneg _)
  linarith

/-- Nonnegativity of every finite periodic transverse energy, including its
zero-gradient modes. -/
theorem spectralEnergy_nonneg
    (D : StationaryModel) {period : ℕ} [NeZero period] (V : H D) :
    0 ≤ spectralEnergy (n := period) D V := by
  unfold spectralEnergy SquareIce.Transverse.energySum
  apply Finset.sum_nonneg
  intro q _hq
  by_cases hs : spectralSinSq q 0 + spectralSinSq q 1 = 0
  · simp [SquareIce.Transverse.harmonicMultiplier, hs]
  · apply mul_nonneg
    · apply SquareIce.Transverse.harmonicMultiplier_nonneg
      · dsimp only
        rw [spectralSinSq_zero_eq_angle]
        exact Real.sin_sq_le_one _
      · dsimp only
        rw [spectralSinSq_one_eq_angle]
        exact Real.sin_sq_le_one _
      · exact lt_of_le_of_ne
          (add_nonneg (spectralSinSq_nonneg q 0) (spectralSinSq_nonneg q 1))
          (Ne.symm hs)
    · exact spectralWeight_nonneg D q V


/-- The observable on the actual signed dyadic interval `(2^M,2^N]`. -/
noncomputable def cumulativeBandObservable (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) : H D :=
  cumulativeObservable D hfinite N - cumulativeObservable D hfinite M

/-- The field cutoff subtraction retains precisely levels `M+1,…,N`. -/
theorem cumulativeBandValue_eq_sum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (ω : Environment) (x : Lattice) :
    (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x -
        (cumulativeNormalizedPhaseField D hfinite M).toFun σ ω x =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω := by
  change (∑ n ∈ Finset.range (N + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω) -
    (∑ n ∈ Finset.range (M + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω) = _
  exact (Finset.sum_Ico_eq_sub
    (fun n => normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ x ω)
    (Nat.succ_le_succ hMN)).symm

/-- The actual marked summand between two cutoffs.  Its radius condition is
literal, including the open lower endpoint and closed upper endpoint. -/
theorem betweenCutoffActiveAt_iff
    (M N : ℕ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    (CutoffActiveAt N i x ω ∧ ¬ CutoffActiveAt M i x ω) ↔
      ∃ hC : FiniteComponentAt i.1 ω,
        componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
          (2 : ℝ) ^ M < dualRadius (normalizedHeight ω) i.1 hC ∧
          dualRadius (normalizedHeight ω) i.1 hC ≤ (2 : ℝ) ^ N := by
  constructor
  · rintro ⟨⟨hC, hp, hupper⟩, hnot⟩
    refine ⟨hC, hp, ?_, hupper⟩
    by_contra hnotlower
    exact hnot ⟨hC, hp, le_of_not_gt hnotlower⟩
  · rintro ⟨hC, hp, hlower, hupper⟩
    refine ⟨⟨hC, hp, hupper⟩, ?_⟩
    rintro ⟨hC', hp', hM⟩
    exact (not_le_of_gt hlower) hM

/-- Exact `(2^M,2^N]` realization of the sum of native marked summands.
Only one dyadic activity fibre can contribute, and each physical component
keeps its normalized summand rather than acquiring seed-wise signs. -/
theorem cumulativeBand_summand_eq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
        normalizedSummand i x ω else 0) =
      if CutoffActiveAt N i x ω ∧ ¬ CutoffActiveAt M i x ω then
        normalizedSummand i x ω else 0 := by
  let f : ℕ → ℝ := fun n =>
    if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
      normalizedSummand i x ω else 0
  calc
    (∑ n ∈ Finset.Ico (M + 1) (N + 1), f n) =
        (∑ n ∈ Finset.range (N + 1), f n) -
          ∑ n ∈ Finset.range (M + 1), f n :=
      Finset.sum_Ico_eq_sub f (Nat.succ_le_succ hMN)
    _ = (if CutoffActiveAt N i x ω then normalizedSummand i x ω else 0) -
        (if CutoffActiveAt M i x ω then normalizedSummand i x ω else 0) := by
      dsimp only [f]
      rw [sum_range_dyadic_eq_cutoffSummand,
        sum_range_dyadic_eq_cutoffSummand]
    _ = _ := by
      by_cases hN : CutoffActiveAt N i x ω
      · by_cases hM : CutoffActiveAt M i x ω <;> simp [hN, hM]
      · have hnotM : ¬ CutoffActiveAt M i x ω := fun hM =>
          hN (CutoffActiveAt.mono hMN hM)
        simp [hN, hnotM]

/-- At the observable level too, the signed dyadic interval is exactly the
sum of the native bands in that interval. -/
theorem cumulativeBandObservable_eq_sum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) :
    cumulativeBandObservable D hfinite M N =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1), dyadicObservable D hfinite n := by
  unfold cumulativeBandObservable
  rw [cumulativeObservable_eq_sum, cumulativeObservable_eq_sum]
  exact (Finset.sum_Ico_eq_sub (fun n => dyadicObservable D hfinite n)
    (Nat.succ_le_succ hMN)).symm

/-- Translation evaluates the nonperiodic signed interval at the translated
face.  No periodicity is imposed on its defining field. -/
theorem translateLp_cumulativeBandObservable
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (z : Lattice) :
    PhaseAugmented.translateLp D 2 z (cumulativeBandObservable D hfinite M N) =ᵐ[law D]
      fun a => (((cumulativeNormalizedPhaseField D hfinite N).toFun a.2 a.1 z -
        (cumulativeNormalizedPhaseField D hfinite M).toFun a.2 a.1 z : ℝ) : ℂ) := by
  unfold cumulativeBandObservable
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (PhaseAugmented.translateLp D 2 z
      (cumulativeObservable D hfinite N)) (PhaseAugmented.translateLp D 2 z
      (cumulativeObservable D hfinite M)),
    translateLp_cumulativeObservable D hfinite N z,
    translateLp_cumulativeObservable D hfinite M z] with a hsub hN hM
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hN, hM, Complex.ofReal_sub]

private lemma norm_sum_sq_eq_sum_of_pairwise
    (D : StationaryModel) (s : Finset ℕ) (f : ℕ → H D)
    (horth : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ⟪f m, f n⟫_ℂ = 0) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  have hnorm_add (x y : H D) :
      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
    calc
      ‖x + y‖ ^ 2 = re ⟪x + y, x + y⟫_ℂ := (inner_self_eq_norm_sq _).symm
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
        simp only [inner_add_left, inner_add_right, map_add]
        rw [inner_re_symm y x, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
        ring
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hnorm_add]
      have hcross : ⟪f a, ∑ n ∈ s, f n⟫_ℂ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro n hn
        exact horth a (Finset.mem_insert_self a s) n (Finset.mem_insert_of_mem hn)
          (by intro h; subst n; exact ha hn)
      rw [hcross]
      have htail : ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
        apply ih
        intro m hm n hn hmn
        exact horth m (Finset.mem_insert_of_mem hm) n (Finset.mem_insert_of_mem hn) hmn
      rw [htail]
      simp

/-- Every Fourier weight of the signed interval is exactly additive over its
native bands, including the zero frequency. -/
theorem cumulativeBand_spectralWeight_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (q : Freq period)
    {M N : ℕ} (hMN : M ≤ N) :
    spectralWeight D q (cumulativeBandObservable D hfinite M N) =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        spectralWeight D q (dyadicObservable D hfinite n) := by
  unfold spectralWeight
  rw [cumulativeBandObservable_eq_sum D hfinite hMN]
  simp_rw [map_sum]
  apply norm_sum_sq_eq_sum_of_pairwise
  intro m _hm n _hn hmn
  exact inner_mode_dyadic_eq_zero_of_ne S hfinite P q hmn

/-- The signed interval's transverse energy is the exact sum of its native
band energies. -/
theorem cumulativeBand_spectralEnergy_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) :
    spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        spectralEnergy (n := period) D (dyadicObservable D hfinite n) := by
  unfold spectralEnergy SquareIce.Transverse.energySum
  calc
    _ = ∑ q : Freq period, ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        SquareIce.Transverse.harmonicMultiplier (spectralSinSq q 0)
          (spectralSinSq q 1) * spectralWeight D q (dyadicObservable D hfinite n) := by
      apply Finset.sum_congr rfl
      intro q _hq
      dsimp only
      rw [cumulativeBand_spectralWeight_eq_sum S hfinite P q hMN, Finset.mul_sum]
    _ = _ := Finset.sum_comm

/-- **Cut-off energy equals signed interval energy.**  This is an identity of
the actual observable, not merely an equality assumed between spectral
measures. -/
theorem cumulativeBand_spectralEnergy_eq_cumulative_sub
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) :
    spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) =
      spectralEnergy (n := period) D (cumulativeObservable D hfinite N) -
        spectralEnergy (n := period) D (cumulativeObservable D hfinite M) := by
  rw [cumulativeBand_spectralEnergy_eq_sum S hfinite P hMN,
    cumulative_spectralEnergy_sub_eq_sum S hfinite P hMN]

/-- Zero-gradient atoms only decrease the multiplier upper bound.  Summing
that transparent estimate gives exactly four times the signed interval mass. -/
theorem cumulativeBand_spectralEnergy_le_four_mul_mass
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) :
    spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) ≤
      4 * ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [cumulativeBand_spectralEnergy_eq_sum S hfinite P hMN, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _hn
  have h := (spectralEnergy_bounds P (dyadicObservable D hfinite n)).2
  have hz := zeroAtom_nonneg D period (dyadicObservable D hfinite n)
  linarith

/-- Quantitative signed-interval transverse bound from uniform original band
second moments on every face. -/
theorem cumulativeBand_qadd_upper_of_originalSecondMoment_bound
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) {K : ℝ}
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω ^ 2 ∂D.π) ≤ K) :
    0 ≤ spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) ∧
      spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) ≤
        4 * K * ((N - M : ℕ) : ℝ) := by
  refine ⟨spectralEnergy_nonneg D _, ?_⟩
  calc
    _ ≤ 4 * ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        ‖dyadicObservable D hfinite n‖ ^ 2 :=
      cumulativeBand_spectralEnergy_le_four_mul_mass S hfinite P hMN
    _ ≤ 4 * ∑ _n ∈ Finset.Ico (M + 1) (N + 1), K := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro n _hn
      exact dyadic_norm_sq_le_of_originalSecondMoment_bound D hfinite n (hbound n)
    _ = 4 * K * ((N - M : ℕ) : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      have hcard : N + 1 - (M + 1) = N - M := by omega
      rw [hcard]
      ring

/-- Base-two logarithm of the ratio of two exact native dyadic radii. -/
theorem logb_two_pow_div_two_pow (M N : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M) = (N : ℝ) - (M : ℝ) := by
  rw [Real.logb_div (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)),
    Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- The same bound in the manuscript's logarithmic radius-ratio form. -/
theorem cumulativeBand_qadd_log_of_originalSecondMoment_bound
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    {M N : ℕ} (hMN : M ≤ N) {K : ℝ}
    (hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω ^ 2 ∂D.π) ≤ K) :
    0 ≤ spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) ∧
      spectralEnergy (n := period) D (cumulativeBandObservable D hfinite M N) ≤
        4 * K * Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M) := by
  have h := cumulativeBand_qadd_upper_of_originalSecondMoment_bound
    S hfinite P hMN hbound
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [logb_two_pow_div_two_pow, Nat.cast_sub hMN]

/-- **Actual logarithmic `qadd` upper package on dyadic radius intervals.**
E3 supplies physical-component modal orthogonality and the accepted grouped
`p=1` moment supplies the common mass bound.  Both physical statistical
interfaces and the translation period remain arguments; no spectral measure
is declared on the nonperiodic full plane. -/
theorem exists_cumulativeBand_qadd_log_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {period : ℕ} [NeZero period]
      (_P : AugmentedCutoffSpectral.TranslationPeriod D period)
      {M N : ℕ}, M ≤ N →
      0 ≤ spectralEnergy (n := period) D
          (cumulativeBandObservable D (actualOddFiniteField D E hradius) M N) ∧
        spectralEnergy (n := period) D
          (cumulativeBandObservable D (actualOddFiniteField D E hradius) M N) ≤
            C * (1 + Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M)) := by
  obtain ⟨K, hK, hbound'⟩ := exists_uniform_originalEvenMoment_allLevels_bound
    D E hradius hcross S 1
  have hbound : ∀ (n : ℕ) (x : Lattice),
      (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D (actualOddFiniteField D E hradius) n)
          x ω ^ 2 ∂D.π) ≤ K := by
    intro n x
    simpa only [mul_one] using (hbound' n x).2
  refine ⟨4 * K, by positivity, ?_⟩
  intro period _ _P M N hMN
  have h := cumulativeBand_qadd_log_of_originalSecondMoment_bound
    S (actualOddFiniteField D E hradius) _P hMN hbound
  have hlog : 0 ≤ Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M) := by
    rw [logb_two_pow_div_two_pow]
    exact sub_nonneg.mpr (by exact_mod_cast hMN)
  refine ⟨h.1, h.2.trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤
      1 + Real.logb 2 ((2 : ℝ) ^ N / (2 : ℝ) ^ M) by linarith)
    (show 0 ≤ (4 : ℝ) * K by positivity)
  exact hmul

end
end SquareIce.Analysis.CumulativeQaddUpper
