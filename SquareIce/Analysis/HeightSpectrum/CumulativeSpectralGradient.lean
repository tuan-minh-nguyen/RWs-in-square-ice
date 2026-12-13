import SquareIce.Analysis.HeightSpectrum.CumulativePhysicalCovarianceRange
import SquareIce.Analysis.HeightSpectrum.CumulativeNormalizedQhtail

/-!
# Masked-gradient control of the cumulative finite spectrum

The finite Fourier resolution gives an exact identity between the physical
first-difference spectral mass and the two squared `L²` norms of one-step
translated differences.  For the literal cumulative one-copy field, the native
radius-masked original-height increments bound both norms by one.  Consequently
its spectral gradient mass is at most two.

The supplied translation period is only the period of the spatial
measure-preserving representation.  No nonperiodic spectral measure, zero-atom
deletion, E3 sign law, `qadd`, `qhtail`, `qhcomp`, O1 or QIP is asserted here.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativeSpectralGradient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentTranslation SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail

noncomputable section

private lemma modeOperator_translateLp_commute
    (D : StationaryModel) {period : ℕ} [NeZero period]
    (q : Freq period) (b : Lattice) (V : H D) :
    modeOperator D q (PhaseAugmented.translateLp D 2 b V) =
      PhaseAugmented.translateLp D 2 b (modeOperator D q V) := by
  simp only [AugmentedCutoffSpectral.TranslationPeriod.modeOperator_apply, map_smul, map_sum]
  apply congrArg (((period : ℂ) * (period : ℂ))⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro a _ha
  apply congrArg (frequencyCharacter q (-a) • ·)
  calc
    PhaseAugmented.translateLp D 2 (point a) (PhaseAugmented.translateLp D 2 b V) =
        PhaseAugmented.translateLp D 2 (b + point a) V :=
      (PhaseAugmented.translateLp_add D 2 b (point a) V).symm
    _ = PhaseAugmented.translateLp D 2 (point a + b) V := by rw [add_comm]
    _ = PhaseAugmented.translateLp D 2 b (PhaseAugmented.translateLp D 2 (point a) V) :=
      PhaseAugmented.translateLp_add D 2 (point a) b V

/-- On a Fourier mode, a unit translation difference has multiplier four times
its half-angle sine square. -/
private lemma spectralWeight_translate_step_sub
    {D : StationaryModel} {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (q : Freq period) (V : H D) (i : Axis) :
    spectralWeight D q (PhaseAugmented.translateLp D 2 (step i) V - V) =
      (4 * spectralSinSq q i) * spectralWeight D q V := by
  let χ := frequencyCharacter q (vertexMod period (step i))
  have hmode : modeOperator D q (PhaseAugmented.translateLp D 2 (step i) V - V) =
      (χ - 1) • modeOperator D q V := by
    rw [map_sub, modeOperator_translateLp_commute, P.translateLp_modeOperator,
      sub_smul, one_smul]
  have hχ : ‖χ - 1‖ ^ 2 = 4 * spectralSinSq q i := by
    have hnorm : ‖χ‖ = 1 := norm_frequencyCharacter _ _
    have hnormSq : Complex.normSq χ = 1 := by
      rw [← Complex.sq_norm, hnorm]
      norm_num
    rw [Complex.sq_norm, Complex.normSq_sub, hnormSq, Complex.normSq_one]
    simp only [map_one, mul_one]
    dsimp only [χ, spectralSinSq]
    simp only [RCLike.re_eq_complex_re]
    ring
  unfold AugmentedCutoffSpectral.TranslationPeriod.spectralWeight
  rw [hmode, norm_smul, mul_pow, hχ]

/-- Exact finite-spectrum form of `eq:trans`: the masked gradient mass is the
sum of the actual translated-difference second moments on the two axes. -/
theorem spectralGradientMass_eq_sum_translate_step_sub_norm_sq
    {D : StationaryModel} {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (V : H D) :
    spectralGradientMass (n := period) D V =
      ∑ i : Axis, ‖PhaseAugmented.translateLp D 2 (step i) V - V‖ ^ 2 := by
  unfold spectralGradientMass SquareIce.Transverse.gradientMassSum
  calc
    (∑ q : Freq period,
        SquareIce.Transverse.gradientSymbol (spectralSinSq q 0) (spectralSinSq q 1) *
          spectralWeight D q V) =
        ∑ q : Freq period, ∑ i : Axis,
          (4 * spectralSinSq q i) * spectralWeight D q V := by
      apply Finset.sum_congr rfl
      intro q _hq
      rw [Fin.sum_univ_two]
      unfold SquareIce.Transverse.gradientSymbol
      ring
    _ = ∑ i : Axis, ∑ q : Freq period,
          (4 * spectralSinSq q i) * spectralWeight D q V := Finset.sum_comm
    _ = ∑ i : Axis, ∑ q : Freq period,
          spectralWeight D q (PhaseAugmented.translateLp D 2 (step i) V - V) := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro q _hq
      exact (spectralWeight_translate_step_sub P q V i).symm
    _ = ∑ i : Axis, ‖PhaseAugmented.translateLp D 2 (step i) V - V‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact P.sum_spectralWeight _

/-- The actual cumulative one-copy phase value, exposed without changing its
finite dyadic sum or its checkerboard anchor. -/
noncomputable def cumulativePhaseValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) : ℝ :=
  (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x

/-- A one-edge native component path. -/
private def edgePath {u v : Lattice} (huv : Adjacent u v) :
    ComponentFacePath u v := .tail (.refl u) huv

/-- At either checkerboard phase, a cumulative value increment is exactly the
corresponding cumulative masked face gradient on its translated environment. -/
theorem cumulativePhaseValue_sub_eq_cumulativeFaceGradient
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) {u v : Lattice} (huv : Adjacent u v) (ω : Environment)
    (hω : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor σ) ω)) :
    cumulativePhaseValue D hfinite N σ v ω - cumulativePhaseValue D hfinite N σ u ω =
      cumulativeFaceGradient N (u - phaseAnchor σ) (v - phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := by
  let a := phaseAnchor σ
  have huv' : Adjacent (u - a) (v - a) := by
    have h := adjacent_add (-a) huv
    simpa only [sub_eq_add_neg] using h
  have hp := cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
    D hfinite N (edgePath huv') hω
  simp only [edgePath, cumulativeNormalizedPathSum, cumulativeNormalizedPathSum_refl,
    zero_add] at hp
  rw [hp]
  change (∑ n ∈ Finset.range (N + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ v ω) -
    (∑ n ∈ Finset.range (N + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ u ω) =
    ∑ n ∈ Finset.range (N + 1),
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n)
        (v - a) (u - a) (translate (phaseAnchor σ) ω)
  simp only [normalizedPhaseValue, normalizedIncrementBetween]
  rw [← Finset.sum_sub_distrib]

/-- A cumulative face gradient on an adjacent edge is either zero or the
literal original-height increment, hence has absolute value at most one. -/
theorem abs_cumulativeFaceGradient_le_one
    (N : ℕ) {u v : Lattice} (huv : Adjacent u v) (ω : Environment)
    (hω : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    |cumulativeFaceGradient N u v ω| ≤ 1 := by
  rcases evenFace_or_oddFace u with hu | hu
  · rw [cumulativeFaceGradient, if_pos hu,
      cumulativeNormalizedGradient_eq_masked_height huv hu
        (hω ⟨v, oddFace_of_even_adjacent huv hu⟩)]
    by_cases ha : CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω
    · rw [if_pos ha]
      rcases height_step_pm (normalizedHeight_oneLipschitz ω) huv with h | h <;>
        rw [h] <;> norm_num
    · rw [if_neg ha]
      norm_num
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    rw [cumulativeFaceGradient, if_neg (not_evenFace_of_oddFace hu),
      cumulativeNormalizedGradient_eq_masked_height (adjacent_symm huv) hv
        (hω ⟨u, hu⟩), abs_neg]
    by_cases ha : CutoffActiveAt N ⟨u, hu⟩ u ω
    · rw [if_pos ha]
      rcases height_step_pm (normalizedHeight_oneLipschitz ω) (adjacent_symm huv) with h | h <;>
        rw [h] <;> norm_num
    · rw [if_neg ha]
      norm_num

/-- Every forward coordinate displacement is an actual adjacent face edge. -/
private lemma adjacent_forward_step (x : Lattice) (i : Axis) : Adjacent x (x + step i) := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- At each fixed phase and axis, the squared cumulative phase increment is AE
at most one.  The finite-component event is transported through the actual
stationary translation by the phase anchor; no default-zero integral is used. -/
theorem ae_cumulativePhaseValue_forward_step_sq_le_one
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (i : Axis) :
    ∀ᵐ ω ∂D.π,
      (cumulativePhaseValue D hfinite N σ (step i) ω -
        cumulativePhaseValue D hfinite N σ 0 ω) ^ 2 ≤ 1 := by
  have hfin : ∀ᵐ ω ∂D.π, ∀ seed : OddFaceIndex,
      FiniteComponentAt seed.1 (translate (phaseAnchor σ) ω) :=
    (D.stationary (phaseAnchor σ)).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_all_iff.mpr hfinite)
  filter_upwards [hfin] with ω hω
  rw [sq_le_one_iff_abs_le_one]
  have hid := cumulativePhaseValue_sub_eq_cumulativeFaceGradient
    D hfinite N σ (adjacent_forward_step 0 i) ω hω
  simp only [zero_add] at hid
  rw [hid]
  simpa only [sub_eq_add_neg, zero_add] using
    abs_cumulativeFaceGradient_le_one N
      (adjacent_add (-phaseAnchor σ) (adjacent_forward_step 0 i))
      (translate (phaseAnchor σ) ω) hω

/-- The augmented translated one-step difference has squared `L²` norm at most
one for each axis. -/
theorem translate_cumulative_step_sub_norm_sq_le_one
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (i : Axis) :
    ‖PhaseAugmented.translateLp D 2 (step i) (cumulativeObservable D hfinite N) -
      cumulativeObservable D hfinite N‖ ^ 2 ≤ 1 := by
  let V := cumulativeObservable D hfinite N
  have hgeom (σ : Phase) : ∀ᵐ ω ∂D.π,
      (cumulativePhaseValue D hfinite N σ (step i) ω -
        cumulativePhaseValue D hfinite N σ 0 ω) ^ 2 ≤ 1 :=
    ae_cumulativePhaseValue_forward_step_sq_le_one D hfinite N σ i
  have htwo : ∀ᵐ ω ∂D.π, ∀ σ : Phase,
      (cumulativePhaseValue D hfinite N σ (step i) ω -
        cumulativePhaseValue D hfinite N σ 0 ω) ^ 2 ≤ 1 := by
    filter_upwards [hgeom 0, hgeom 1] with ω h0 h1
    intro σ
    rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
    · exact h0
    · exact h1
  have hprod : ∀ᵐ a ∂law D, ∀ σ : Phase,
      (cumulativePhaseValue D hfinite N σ (step i) a.1 -
        cumulativePhaseValue D hfinite N σ 0 a.1) ^ 2 ≤ 1 :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.ae htwo
  have hbound : ∀ᵐ a ∂law D,
      ‖(PhaseAugmented.translateLp D 2 (step i) V - V) a‖ ≤ (1 : ℝ) := by
    filter_upwards [Lp.coeFn_sub (PhaseAugmented.translateLp D 2 (step i) V) V,
      translateLp_cumulativeObservable D hfinite N (step i),
      translateLp_cumulativeObservable D hfinite N 0,
      hprod] with a hsub htrans h0 hs
    rw [hsub]
    change ‖(PhaseAugmented.translateLp D 2 (step i) V) a - V a‖ ≤ (1 : ℝ)
    dsimp only [V]
    rw [PhaseAugmented.translateLp_zero] at h0
    rw [htrans, h0]
    change ‖((cumulativePhaseValue D hfinite N a.2 (step i) a.1 : ℝ) : ℂ) -
      ((cumulativePhaseValue D hfinite N a.2 0 a.1 : ℝ) : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact hs a.2
  have hnorm : ‖PhaseAugmented.translateLp D 2 (step i) V - V‖ ≤ 1 := by
    simpa [measureUnivNNReal, coe_measureUnivNNReal,
      IsProbabilityMeasure.measure_univ] using
      Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) hbound
  nlinarith [norm_nonneg (PhaseAugmented.translateLp D 2 (step i) V - V)]

/-- **Bounded masked spectral gradient.**  The factor is exactly two: one
for each coordinate axis, with no deleted zero mode or changed normalization. -/
theorem cumulative_spectralGradientMass_le_two
    {D : StationaryModel} {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    spectralGradientMass (n := period) D (cumulativeObservable D hfinite N) ≤ 2 := by
  rw [spectralGradientMass_eq_sum_translate_step_sub_norm_sq P]
  calc
    (∑ i : Axis, ‖PhaseAugmented.translateLp D 2 (step i)
        (cumulativeObservable D hfinite N) - cumulativeObservable D hfinite N‖ ^ 2) ≤
        ∑ _i : Axis, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact translate_cumulative_step_sub_norm_sq_le_one D hfinite N i
    _ = 2 := by simp

/-- The manuscript's corrected spectral sandwich, retaining `Z` explicitly:
`0 ≤ 4(M-Z)-E ≤ 1`.  No large-period or nonperiodic zero-atom premise is needed. -/
theorem cumulative_corrected_spectral_sandwich
    {D : StationaryModel} {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    0 ≤ 4 * (‖cumulativeObservable D hfinite N‖ ^ 2 -
        cumulativeZeroAtom D hfinite period N) -
      spectralEnergy (n := period) D (cumulativeObservable D hfinite N) ∧
    4 * (‖cumulativeObservable D hfinite N‖ ^ 2 -
        cumulativeZeroAtom D hfinite period N) -
      spectralEnergy (n := period) D (cumulativeObservable D hfinite N) ≤ 1 := by
  unfold cumulativeZeroAtom
  have h := spectralEnergy_bounds P (cumulativeObservable D hfinite N)
  have hg := cumulative_spectralGradientMass_le_two P hfinite N
  constructor <;> nlinarith [h.1, h.2, hg]

end

end SquareIce.Analysis.CumulativeSpectralGradient
