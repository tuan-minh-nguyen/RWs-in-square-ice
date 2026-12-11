import SquareIce.Analysis.PlanarLongTransverseEnergy
import SquareIce.Analysis.O2TranslationCovariance
import SquareIce.Analysis.O2SpectralTraceLimit
import SquareIce.InfiniteVolume.PhaseFaceGradient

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
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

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
  have hzero (z : Lattice) (hz : (M : ℝ) < lInfinityDist 0 z) :
      ⟪V, translateLp D 2 z V⟫_ℂ = 0 := by
    simpa only [translateLp_zero, V] using inner_translate_eq_zero_of_dist S hfinite hI hz
  obtain ⟨g, _, _, _, hν, hn, hc⟩ := exists_spectralDensity_of_innerCovariance_range D V M hzero
  exact ⟨_, hν, hn, hc⟩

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

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.Components ComponentBandBridge
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open RealRadiusCutoffSpectral O2FiniteSpectralDensity O2SpectralTraceLimit
open SquareIce.MassiveMultiplier.MassZeroSpectralStrong

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The averaged planar bands have a bounded continuous spectral density.
The transverse energy is the integral of the transverse Fourier multiplier
against this spectral measure. -/
theorem exists_planarAverages_spectralDensity {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hK : ∀ j ∈ Finset.Ico n m, ∀ a ∈ K j, lInfinityDist a 0 ≤ (2 : ℝ) ^ m) :
    let v := ∑ j ∈ Finset.Ico n m, ∑ a ∈ K j,
      η j a • translateLp D 2 a (planarDyadicObservable D j)
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ (6 * (2 : ℝ) ^ m + 1) ^ 2 * ‖v‖ ^ 2) ∧
      let ν := (volume : Measure Torus).withDensity fun x => ENNReal.ofReal (g x)
      IsFiniteMeasure ν ∧ (∀ x, ν {x} = 0) ∧ HasCovariance D v ν ∧
        transverseEnergy D v = ∫ x, transverseSymbol x ∂ν := by
  intro v
  let M := 3 * ⌈(2 : ℝ) ^ m⌉₊
  have hzero (z : Lattice) (hz : (M : ℝ) < lInfinityDist 0 z) :
      ⟪v, translateLp D 2 z v⟫_ℂ = 0 := by
    apply planarAverages_covariance_eq_zero_of_far S hf n m K η hK z
    simpa only [M, Nat.cast_mul, Nat.cast_ofNat] using hz
  obtain ⟨g, hgc, hgn, hgb, hν, hn, hc⟩ := exists_spectralDensity_of_innerCovariance_range D v M hzero
  have hM : (M : ℝ) = 3 * (2 : ℝ) ^ m := by
    have he : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
    simp only [M, ← he, Nat.ceil_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [hM, ← mul_assoc, show (2 : ℝ) * 3 = 6 by norm_num] at hgb
  let ν := (volume : Measure Torus).withDensity fun x => ENNReal.ofReal (g x)
  let _ : IsFiniteMeasure ν := hν
  exact ⟨g, hgc, hgn, hgb, hν, hn, hc, transverseEnergy_eq_integral D v ν hc⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
