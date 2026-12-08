import SquareIce.Components.RealRadiusCutoffCovariance
import SquareIce.Analysis.O2TranslationCovariance
import SquareIce.Analysis.O2SpectralTraceLimit

/-!
# Nonperiodic spectral additivity for real component radii

We use the bounded real-radius fields on the two-phase stationary law.
The coherent conditional sign law makes disjoint radius selections
orthogonal at every translate. The finite support of each covariance
gives its spectral measure on the torus.
-/

open scoped ENNReal InnerProduct ComplexConjugate
open Classical Filter InnerProductSpace MeasureTheory

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open SquareIce.Components SquareIce.InfiniteVolume
open PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open O2ActualSpectralExistence O2CutoffSpectralDensity O2FiniteSpectralDensity
open O2SpectralExistence O2SpectralResolvent O2SpectralTraceLimit
open AugmentedCutoffSpectral AugmentedCutoffSpectral.TranslationPeriod
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The real cutoff evaluated at the origin on the augmented stationary law. -/
def observable (D : StationaryModel) (I : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) : phaseH D :=
  fieldObservable D (phaseField I M hI)

private lemma ae_translate_observable (D : StationaryModel) {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (x : Lattice) :
    translateLp D 2 x (observable D I M hI) =ᵐ[law D]
      fun a => (phaseValue I M a.2 x a.1 : ℂ) :=
  translateLp_fieldObservable D (phaseField I M hI) x

/-- The augmented second moment averages the original second moment at
the two phase anchors, with the original law in both integrals. -/
theorem norm_observable_sq_eq_integral (D : StationaryModel) {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) :
    ‖observable D I M hI‖ ^ 2 =
      ∫ σ, (∫ ω, value I M (0 - phaseAnchor σ) ω ^ 2 ∂D.π) ∂phaseLaw := by
  let V := observable D I M hI
  let r : PhaseAugmented.Ω → ℝ := fun a => phaseValue I M a.2 0 a.1 ^ 2
  have hcoe := ae_translate_observable D hI 0
  rw [translateLp_zero] at hcoe
  have hrep : (fun a => ⟪V a, V a⟫_ℂ) =ᵐ[law D] fun a => (r a : ℂ) := by
    filter_upwards [hcoe] with a ha
    rw [show V a = (phaseValue I M a.2 0 a.1 : ℂ) from ha]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp := (L2.integrable_inner (𝕜 := ℂ) V V).congr hrep
  have hV := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) V
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp] at hV
  have hphase (σ : Phase) :
      (∫ ω, (r (ω, σ) : ℂ) ∂D.π) =
        ((∫ ω, value I M (0 - phaseAnchor σ) ω ^ 2 ∂D.π : ℝ) : ℂ) := by
    let z := phaseAnchor σ
    let f := fun ω => value I M (0 - z) ω ^ 2
    change (∫ ω, (f (translate z ω) : ℂ) ∂D.π) = _
    rw [integral_complex_ofReal]
    exact congrArg Complex.ofReal
      (MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f)
  simp_rw [hphase] at hV
  rw [integral_complex_ofReal] at hV
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hV.symm

theorem norm_observable_sq_le_of_integral_le (D : StationaryModel)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) {K : ℝ}
    (hK : ∀ x, (∫ ω, value I M x ω ^ 2 ∂D.π) ≤ K) :
    ‖observable D I M hI‖ ^ 2 ≤ K := by
  rw [norm_observable_sq_eq_integral]
  calc
    _ ≤ ∫ _σ : Phase, K ∂phaseLaw := integral_mono_of_nonneg
      (ae_of_all _ fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (integrable_const K) (ae_of_all _ fun _ => hK _)
    _ = K := by simp

private lemma observable_union (D : StationaryModel) {I J : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (hU : I ∪ J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) :
    observable D (I ∪ J) M hU = observable D I M hI + observable D J M hJ := by
  have h₁ := ae_translate_observable D hI 0
  have h₂ := ae_translate_observable D hJ 0
  have h₃ := ae_translate_observable D hU 0
  simp only [translateLp_zero] at h₁ h₂ h₃
  apply Lp.ext
  filter_upwards [h₁, h₂, h₃, Lp.coeFn_add (observable D I M hI) (observable D J M hJ)]
    with a hi hj hu hadd
  rw [hadd, Pi.add_apply, hi, hj, hu, ← Complex.ofReal_add]
  unfold phaseValue value
  rw [cylinder_union _ _ hIJ]

private lemma inner_translate_eq_zero (D : StationaryModel)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (x y : Lattice)
    (hzero : ∀ u v : Lattice, lInfinityDist u v = lInfinityDist x y →
      (∫ ω, value I M u ω * value J M v ω ∂D.π) = 0) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D J M hJ)⟫_ℂ = 0 := by
  let V := translateLp D 2 x (observable D I M hI)
  let W := translateLp D 2 y (observable D J M hJ)
  let r : PhaseAugmented.Ω → ℝ := fun a => phaseValue I M a.2 x a.1 * phaseValue J M a.2 y a.1
  have hrep : (fun a => ⟪V a, W a⟫_ℂ) =ᵐ[law D] fun a => (r a : ℂ) := by
    filter_upwards [ae_translate_observable D hI x, ae_translate_observable D hJ y] with a hi hj
    dsimp only [V, W]
    rw [hi, hj]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp := (L2.integrable_inner (𝕜 := ℂ) V W).congr hrep
  change ⟪V, W⟫_ℂ = 0
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp]
  have hphase (σ : Phase) : (∫ ω, (r (ω, σ) : ℂ) ∂D.π) = 0 := by
    let z := phaseAnchor σ
    let f := fun ω => value I M (x - z) ω * value J M (y - z) ω
    have hf : (∫ ω, f ω ∂D.π) = 0 :=
      hzero (x - z) (y - z) (by simp [lInfinityDist, sub_eq_add_neg])
    change (∫ ω, (f (translate z ω) : ℂ) ∂D.π) = 0
    rw [integral_complex_ofReal]
    have hshift : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
      MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
    exact (congrArg Complex.ofReal (hshift.trans hf)).trans Complex.ofReal_zero
  simp_rw [hphase, integral_zero]

private lemma inner_translate_eq_zero_of_dist {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    {x y : Lattice} (hxy : (M : ℝ) < lInfinityDist x y) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D I M hI)⟫_ℂ = 0 :=
  inner_translate_eq_zero D hI hI x y (fun _ _ h =>
    integral_value_mul_eq_zero_of_dist S hfinite hI (h.symm ▸ hxy))

theorem inner_translate_eq_zero_of_disjoint {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) (x y : Lattice) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D J M hJ)⟫_ℂ = 0 :=
  inner_translate_eq_zero D hI hJ x y (fun u v _ =>
    integral_value_mul_eq_zero_of_disjoint S hfinite hI hJ hIJ u v)

/-- The second moments add for disjoint selections of radii. -/
theorem norm_observable_union_sq {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (hU : I ∪ J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) :
    ‖observable D (I ∪ J) M hU‖ ^ 2 =
      ‖observable D I M hI‖ ^ 2 + ‖observable D J M hJ‖ ^ 2 := by
  have h := inner_translate_eq_zero_of_disjoint S hfinite hI hJ hIJ 0 0
  rw [translateLp_zero, translateLp_zero] at h
  rw [observable_union D hI hJ hU hIJ]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

theorem norm_observable_sq_le_of_subset {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : I ⊆ J) :
    ‖observable D I M hI‖ ^ 2 ≤ ‖observable D J M hJ‖ ^ 2 := by
  have hd : Disjoint I (J \ I) := Set.disjoint_left.mpr (fun _ hi hj => hj.2 hi)
  have he : I ∪ (J \ I) = J := by
    ext r
    constructor
    · rintro (hi | hj)
      · exact hIJ hi
      · exact hj.1
    · intro hj
      by_cases hi : r ∈ I
      · exact Or.inl hi
      · exact Or.inr ⟨hj, hi⟩
  have h := norm_observable_union_sq S hfinite hI (fun _ h => hJ h.1)
    (he.symm ▸ hJ) hd
  simp only [he] at h
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The Fourier coefficients of a translation spectral measure are the
covariances of the observable with its lattice translates. -/
def HasCovariance (D : StationaryModel) (V : phaseH D) (ν : Measure Torus) : Prop :=
  ∀ z : Lattice, (∫ t, character z t ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ

/-- Every bounded real-radius selection has a finite spectral measure,
absolutely continuous in the construction and with zero mass at each point. -/
theorem exists_spectrum {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ (∀ t, ν {t} = 0) ∧
      HasCovariance D (observable D I M hI) ν := by
  let V := observable D I M hI
  let s := (centeredFaceBox (0 : Lattice) M).image latticeFrequency
  have hmem (z : Frequency) :
      z ∈ s ↔ frequencyLattice z ∈ centeredFaceBox 0 M := by
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      simpa only [frequencyLattice_latticeFrequency] using ha
    · intro hz
      exact Finset.mem_image.mpr ⟨_, hz, latticeFrequency_frequencyLattice z⟩
  have hneg (z : Frequency) : -z ∈ s ↔ z ∈ s := by
    rw [hmem, hmem]
    change -(frequencyLattice z) ∈ centeredFaceBox 0 M ↔ _
    simp only [mem_centeredFaceBox, Prod.fst_zero, Prod.snd_zero, sub_zero,
      Prod.fst_neg, Prod.snd_neg]
    omega
  have hs : s.image Neg.neg = s := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact (hneg a).2 ha
    · intro hz
      exact Finset.mem_image.mpr ⟨-z, (hneg z).2 hz, neg_neg z⟩
  have hzero : ∀ z ∉ s, innerCovariance D V z = 0 := by
    intro z hz
    have hdist : (M : ℝ) < lInfinityDist 0 (frequencyLattice z) := by
      apply lt_of_not_ge
      intro hb
      apply hz
      apply (hmem z).2
      have hsym : lInfinityDist 0 (frequencyLattice z) =
          lInfinityDist (frequencyLattice z) 0 := by
        rw [lInfinityDist_eq_dist, lInfinityDist_eq_dist, dist_comm]
      rw [hsym, lInfinityDist, max_le_iff] at hb
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hb
      rw [mem_centeredFaceBox]
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
      exact ⟨abs_le.mp (by exact_mod_cast hb.1), abs_le.mp (by exact_mod_cast hb.2)⟩
    have h := inner_translate_eq_zero_of_dist S hfinite hI hdist
    simpa only [translateLp_zero, innerCovariance, V] using h
  obtain ⟨ν, hν, hdef, hcoef⟩ := exists_spectralMeasure_of_finiteCovariance
    s (innerCovariance D V) hzero (positiveCovariance_innerCovariance D V)
    hs (innerCovariance_neg D V)
  refine ⟨ν, hν, fun t => ?_, fun z => ?_⟩
  · rw [hdef]
    exact withDensity_absolutelyContinuous _ _ (torus_volume_singleton t)
  · rw [character, hcoef]
    simp only [innerCovariance, frequencyLattice_latticeFrequency, V]

/-- The sum of the two spectral measures describes the union of the two
disjoint radius sets, including the covariance at every lattice translate. -/
theorem exists_additive_spectra {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (hU : I ∪ J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) :
    ∃ νI νJ : Measure Torus, IsFiniteMeasure νI ∧ IsFiniteMeasure νJ ∧
      (∀ t, νI {t} = 0 ∧ νJ {t} = 0) ∧
      HasCovariance D (observable D I M hI) νI ∧
      HasCovariance D (observable D J M hJ) νJ ∧
      HasCovariance D (observable D (I ∪ J) M hU) (νI + νJ) := by
  obtain ⟨νI, hνI, hIatom, hcovI⟩ := exists_spectrum S hfinite hI
  obtain ⟨νJ, hνJ, hJatom, hcovJ⟩ := exists_spectrum S hfinite hJ
  let _ : IsFiniteMeasure νI := hνI
  let _ : IsFiniteMeasure νJ := hνJ
  have hchar (ν : Measure Torus) [IsFiniteMeasure ν] (z : Lattice) :
      Integrable (fun t => character z t) ν :=
    (character z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨νI, νJ, hνI, hνJ, fun t => ⟨hIatom t, hJatom t⟩, hcovI, hcovJ, fun z => ?_⟩
  have hi := inner_translate_eq_zero_of_disjoint S hfinite hI hJ hIJ 0 z
  have hj := inner_translate_eq_zero_of_disjoint S hfinite hJ hI hIJ.symm 0 z
  rw [translateLp_zero] at hi hj
  rw [integral_add_measure (hchar νI z) (hchar νJ z), hcovI z, hcovJ z,
    observable_union D hI hJ hU hIJ, map_add]
  simp only [inner_add_left, inner_add_right, hi, hj, add_zero, zero_add]

/-- The sum of the squared norms of the two projected physical currents. -/
def transverseEnergy (D : StationaryModel) (V : phaseH D) : ℝ :=
  ‖(forwardGradient D).range.topologicalClosure.starProjection (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection (streamCurrentTwo D V)‖ ^ 2

/-- The transverse energy of the observable is the integral of its
transverse Fourier multiplier. -/
theorem transverseEnergy_eq_integral (D : StationaryModel) (V : phaseH D)
    (ν : Measure Torus) [IsFiniteMeasure ν] (hν : HasCovariance D V ν) :
    transverseEnergy D V = ∫ t, transverseSymbol t ∂ν := by
  let m : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hm (n : ℕ) : 0 < m n := by dsimp [m]; positivity
  exact projection_trace_eq_spectralIntegral D V ν hν m hm
    tendsto_one_div_add_atTop_nhds_zero_nat

private lemma mass_eq_norm_sq (D : StationaryModel) (V : phaseH D)
    (ν : Measure Torus) (hν : HasCovariance D V ν) : ν.real Set.univ = ‖V‖ ^ 2 := by
  have h := hν 0
  rw [translateLp_zero, inner_self_eq_norm_sq_to_K] at h
  simp only [character_zero, integral_const, Complex.real_smul, mul_one] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h

/-- The transverse energy splits exactly at any two real cutoffs. The right
side is the energy of the literal dual radius interval `(R,L]` on the
augmented law. -/
theorem transverseEnergy_Iic_sub_Iic {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hL : L ≤ (M : ℝ) + 1) :
    let V₀ := observable D (Set.Iic R) M (Set.Iic_subset_Iic.mpr (hRL.trans hL))
    let V₁ := observable D (Set.Ioc R L) M (fun _ h => h.2.trans hL)
    let V₂ := observable D (Set.Iic L) M (Set.Iic_subset_Iic.mpr hL)
    transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
      0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 := by
  dsimp only
  have hu := Set.Iic_union_Ioc_eq_Iic hRL
  have hd : Disjoint (Set.Iic R) (Set.Ioc R L) := Set.Iic_disjoint_Ioc le_rfl
  obtain ⟨νI, νJ, hνI, hνJ, hn, hI, hJ, hU⟩ :=
    exists_additive_spectra S hfinite (Set.Iic_subset_Iic.mpr (hRL.trans hL))
      (fun _ h => h.2.trans hL) (hu.symm ▸ Set.Iic_subset_Iic.mpr hL) hd
  let _ : IsFiniteMeasure νI := hνI
  let _ : IsFiniteMeasure νJ := hνJ
  have hspec : HasCovariance D (observable D (Set.Iic L) M (Set.Iic_subset_Iic.mpr hL))
      (νI + νJ) := by
    simpa only [hu] using hU
  have him (ν : Measure Torus) [IsFiniteMeasure ν] : Integrable transverseSymbol ν :=
    Integrable.of_bound (continuous_numerator.measurable.div
      continuous_lambda.measurable).aestronglyMeasurable 4 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (transverseSymbol_bounds t).1]
      exact (transverseSymbol_bounds t).2)
  have hbound := (integral_transverseSymbol_bounds νJ (hn 0).2).2
  rw [mass_eq_norm_sq D _ νJ hJ] at hbound
  simp only [transverseEnergy_eq_integral D _ _ hI, transverseEnergy_eq_integral D _ _ hJ,
    transverseEnergy_eq_integral D _ _ hspec]
  rw [integral_add_measure (him νI) (him νJ), add_sub_cancel_left]
  exact ⟨rfl, integral_nonneg (fun t => (transverseSymbol_bounds t).1), hbound⟩

end
end SquareIce.Analysis.RealRadiusCutoffSpectral
