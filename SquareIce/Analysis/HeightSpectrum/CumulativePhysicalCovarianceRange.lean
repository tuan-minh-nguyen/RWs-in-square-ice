import SquareIce.Analysis.HeightSpectrum.CumulativePhysicalOrthogonality
import SquareIce.Components.Heights.CompatibleSquareIceUnsignedCovariance

/-!
# Finite covariance range of the actual cumulative normalized cutoff

The physical-component unsigned covariance kernel vanishes between two faces
at distance at least the upper dyadic radius. The proof uses literal component
potentials and dual fills, not independence of odd-face marks. Physical E3
transports it to the original law, both phases and the cumulative observable.

For the zeroth cumulative cutoff this also computes the exact finite-period
zero atom: total mass divided by squared period. A fixed finite-period zero
atom therefore does not vanish; a large-box/nonperiodic limit remains separate.

No E1/E3/E4/E5 theorem, nonperiodic spectral measure, `qadd`, `qhtail`,
`qhcomp`, O1 or QIP is asserted.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.CumulativePhysicalCovarianceRange

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

private lemma mem_complementComponent_of_componentIndex_eq
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    {i j : s} (hij : componentIndex hgood i = componentIndex hgood j) :
    j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 := by
  have hown : j.1 ∈ physicalComponent hgood j :=
    (mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
      (seed_mem_complementComponent _ _)
  have hc : physicalComponent hgood i = physicalComponent hgood j :=
    congrArg Subtype.val hij
  rw [← hc] at hown
  exact (mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hown

private lemma unsignedNormalizedSummand_mul_eq_zero_of_sameComponent
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {n : ℕ} {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (hall : (AEActualBandData.dyadicBand D hfinite n).AllFiniteAt ω)
    {i j : s} {x y : Lattice}
    (hij : componentIndex hgood i = componentIndex hgood j)
    (hi : RadiusActiveAt (dyadicScale n) i.1 x ω)
    (hj : RadiusActiveAt (dyadicScale n) j.1 y ω)
    (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    unsignedNormalizedSummand i.1 x ω * unsignedNormalizedSummand j.1 y ω = 0 := by
  exfalso
  obtain ⟨hCi, hpi, _hli, hri⟩ := hi
  obtain ⟨hCj, hpj, _hlj, _hrj⟩ := hj
  have hjmem := mem_complementComponent_of_componentIndex_eq hgood hij
  let B := AEActualBandData.dyadicBand D hfinite n
  let G := B.fullGeometry hall
  have hpx : G.potential i.1 x ≠ 0 := by
    change componentPotential (normalizedHeight ω) i.1.1 (hall i.1) x ≠ 0
    exact hpi
  have heq := componentPotential_eq_of_mem hjmem hCj (hall i.1)
  have hpy : G.potential i.1 y ≠ 0 := by
    change componentPotential (normalizedHeight ω) i.1.1 (hall i.1) y ≠ 0
    rw [← heq]
    exact hpj
  have hxfill : G.toAmbient x ∈ G.fill i.1 :=
    (B.fullGeometry_planarSupport hall).mem_fill hpx
  have hyfill : G.toAmbient y ∈ G.fill i.1 :=
    (B.fullGeometry_planarSupport hall).mem_fill hpy
  have hd := G.dist_le_radius_sub_one hxfill hyfill
  rw [show G.radius i.1 = dualRadius (normalizedHeight ω) i.1.1 (hall i.1) from rfl,
    show G.toAmbient = integerToPlane from rfl, dist_integerToPlane] at hd
  have hr : dualRadius (normalizedHeight ω) i.1.1 (hall i.1) ≤ (2 : ℝ) ^ n := by
    simpa only [two_mul_dyadicScale] using hri
  linarith

/-- The complete same-band unsigned kernel vanishes outside the dyadic radius.
All coherent marked pairs and inverse multiplicities remain in the sum. -/
theorem unsignedCrossKernel_dyadic_eq_zero_of_lInfinityDist
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {n : ℕ} {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (hall : (AEActualBandData.dyadicBand D hfinite n).AllFiniteAt ω)
    {x y : Lattice} (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    unsignedCrossKernel (dyadicScale n) (dyadicScale n) s hgood x y = 0 := by
  classical
  unfold unsignedCrossKernel
  apply Finset.sum_eq_zero
  intro i _hi
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hij : componentIndex hgood i = componentIndex hgood j
  · by_cases hi : RadiusActiveAt (dyadicScale n) i.1 x ω
    · by_cases hj : RadiusActiveAt (dyadicScale n) j.1 y ω
      · simp only [hij, hi, hj, if_true]
        exact unsignedNormalizedSummand_mul_eq_zero_of_sameComponent
          D hfinite hgood hall hij hi hj hxy
      · simp [hi, hj]
    · simp [hi]
  · simp [hij]

/-- The native same-band unsigned kernel vanishes almost surely. -/
theorem ae_originalUnsignedCrossKernel_dyadic_eq_zero_of_lInfinityDist
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) {x y : Lattice} (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    ∀ᵐ ω ∂D.π, originalUnsignedCrossKernel D hfinite n n x y ω = 0 := by
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x y
  filter_upwards [ae_goodSeeds D hfinite s, B.ae_allFiniteAt] with ω hgood hall
  unfold originalUnsignedCrossKernel
  dsimp only
  rw [dif_pos hgood]
  exact unsignedCrossKernel_dyadic_eq_zero_of_lInfinityDist
    D hfinite hgood hall hxy

/-- Physical E3 gives zero same-band product integral on the original law. -/
theorem integral_originalSameBandMoment_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) {x y : Lattice} (hxy : (2 : ℝ) ^ n ≤ lInfinityDist x y) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) = 0 := by
  rw [integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite n n x y]
  exact integral_eq_zero_of_ae
    (ae_originalUnsignedCrossKernel_dyadic_eq_zero_of_lInfinityDist
      D hfinite n hxy)

private lemma lInfinityDist_sub_right (x y z : Lattice) :
    lInfinityDist (x - z) (y - z) = lInfinityDist x y := by
  simp [lInfinityDist, sub_eq_add_neg]

/-- The same-band covariance range at either literal checkerboard phase. -/
theorem integral_originalPhaseSameBandMoment_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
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
    apply integral_originalSameBandMoment_eq_zero_of_lInfinityDist S hfinite n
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
theorem inner_translate_dyadic_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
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
        rw [integral_originalPhaseSameBandMoment_eq_zero_of_lInfinityDist
          S hfinite n σ hzw]
        rfl
  simp_rw [hphase, integral_zero]

/-- The cumulative normalized cutoff has zero augmented covariance at
separation at least `2^N`. Equal levels use planar support; unequal levels use
established physical-component E3 orthogonality. -/
theorem inner_translate_cumulative_eq_zero_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {z w : Lattice} (hzw : (2 : ℝ) ^ N ≤ lInfinityDist z w) :
    ⟪PhaseAugmented.translateLp D 2 z (cumulativeObservable D hfinite N),
      PhaseAugmented.translateLp D 2 w (cumulativeObservable D hfinite N)⟫_ℂ = 0 := by
  rw [cumulativeObservable_eq_sum]
  simp only [map_sum, sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hmn : m = n
  · subst n
    apply inner_translate_dyadic_eq_zero_of_lInfinityDist S hfinite m
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm))).trans hzw
  · exact inner_translate_dyadic_eq_zero_of_ne S hfinite (Ne.symm hmn) z w

private lemma one_le_lInfinityDist_zero_of_ne_zero {z : Lattice} (hz : z ≠ 0) :
    1 ≤ lInfinityDist 0 z := by
  have hz' : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_cases h₁ : z.1 = 0
    · refine Or.inr ?_
      intro h₂
      exact hz (Prod.ext h₁ h₂)
    · exact Or.inl h₁
  rcases hz' with h₁ | h₂
  · have habs : (1 : ℝ) ≤ |(z.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h₁
    exact habs.trans (by simpa [lInfinityDist] using
      (le_max_left (|(z.1 : ℝ)|) (|(z.2 : ℝ)|)))
  · have habs : (1 : ℝ) ≤ |(z.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h₂
    exact habs.trans (by simpa [lInfinityDist] using
      (le_max_right (|(z.1 : ℝ)|) (|(z.2 : ℝ)|)))

/-- Exact finite-period zero atom of the zeroth cumulative cutoff. Only the
zero residue contributes; a large-period/nonperiodic Cesàro step remains. -/
theorem cumulativeZeroAtom_levelZero
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period : ℕ) [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) :
    (period : ℝ) ^ 2 * cumulativeZeroAtom D hfinite period 0 =
      ‖cumulativeObservable D hfinite 0‖ ^ 2 := by
  let V := cumulativeObservable D hfinite 0
  have hcov (a : Freq period) (ha : a ≠ 0) :
      re ⟪V, PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ = 0 := by
    have hpa : point a ≠ 0 := by
      intro hzero
      have hm := vertexMod_point a
      rw [hzero] at hm
      apply ha
      rw [← hm]
      simp [vertexMod]
    have hdist : (2 : ℝ) ^ (0 : ℕ) ≤ lInfinityDist 0 (point a) := by
      simpa using one_le_lInfinityDist_zero_of_ne_zero hpa
    have h := inner_translate_cumulative_eq_zero_of_lInfinityDist S hfinite 0 hdist
    simpa only [PhaseAugmented.translateLp_zero, map_zero] using congrArg re h
  have hsum :
      re ⟪V, ∑ a : Freq period,
        PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ = ‖V‖ ^ 2 := by
    rw [inner_sum, map_sum]
    calc
      (∑ a : Freq period, re ⟪V,
          PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ) =
          re ⟪V, PhaseAugmented.translateLp D 2 (point (0 : Freq period)) V⟫_ℂ := by
        apply Finset.sum_eq_single (0 : Freq period)
        · intro b _hb hb0
          exact hcov b hb0
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      _ = ‖V‖ ^ 2 := by
        rw [show point (0 : Freq period) = (0 : Lattice) by simp [point],
          PhaseAugmented.translateLp_zero]
        exact inner_self_eq_norm_sq V
  have hmode := P.inner_modeOperator (0 : Freq period) V
  rw [AugmentedCutoffSpectral.TranslationPeriod.modeOperator_apply] at hmode
  have hchar (a : Freq period) : frequencyCharacter (0 : Freq period) a = 1 := by
    simp [frequencyCharacter]
  simp only [hchar, one_smul, inner_smul_right] at hmode
  have hc : ((period : ℂ) * (period : ℂ))⁻¹ =
      ((((period : ℝ) * (period : ℝ))⁻¹ : ℝ) : ℂ) := by
    calc
      ((period : ℂ) * (period : ℂ))⁻¹ =
          (((((period : ℝ) * (period : ℝ)) : ℝ) : ℂ))⁻¹ := by
        norm_cast
        exact (Complex.ofReal_inv (((period * period : ℕ) : ℝ))).symm
      _ = ((((period : ℝ) * (period : ℝ))⁻¹ : ℝ) : ℂ) :=
        (Complex.ofReal_inv ((period : ℝ) * (period : ℝ))).symm
  rw [hc] at hmode
  have hscaled := RCLike.re_ofReal_mul
    (((period : ℝ) * (period : ℝ))⁻¹)
    (⟪V, ∑ a : Freq period,
      PhaseAugmented.translateLp D 2 (point a) V⟫_ℂ)
  rw [hsum] at hscaled
  have hreal : ((period : ℝ) * (period : ℝ))⁻¹ * ‖V‖ ^ 2 =
      spectralWeight D (0 : Freq period) V := hscaled.symm.trans hmode
  change (period : ℝ) ^ 2 * spectralWeight D (0 : Freq period) V = ‖V‖ ^ 2
  rw [← hreal]
  have hp : (period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne period)
  field_simp

end

end SquareIce.Analysis.CumulativePhysicalCovarianceRange

namespace SquareIce.Analysis.CumulativePhysicalCovarianceRange

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- A nonzero zeroth-cutoff observable has strictly positive zero atom in every
fixed finite periodic resolution.  This is an obstruction to deleting the zero
mode before taking a large-period/nonperiodic limit. -/
theorem cumulativeZeroAtom_levelZero_pos_of_ne_zero
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (period : ℕ) [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period)
    (hV : cumulativeObservable D hfinite 0 ≠ 0) :
    0 < cumulativeZeroAtom D hfinite period 0 := by
  have hpR : 0 < (period : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne period)
  have hp : 0 < (period : ℝ) ^ 2 := sq_pos_of_pos hpR
  have hnorm : 0 < ‖cumulativeObservable D hfinite 0‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hV)
  have h := cumulativeZeroAtom_levelZero S hfinite period P
  nlinarith

end

end SquareIce.Analysis.CumulativePhysicalCovarianceRange
