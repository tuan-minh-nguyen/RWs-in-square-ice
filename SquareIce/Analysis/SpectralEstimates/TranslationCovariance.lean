import SquareIce.Analysis.SpectralEstimates.FrequencyLattice
import SquareIce.Analysis.SpectralEstimates.SpectralExistence
import SquareIce.Components.Geometry.DualFill
import SquareIce.InfiniteVolume.PhaseSectorBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option warningAsError true

/-! # Translation covariance and Haar measure on the unit torus -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory UnitAddTorus RCLike InnerProductSpace

namespace SquareIce.Analysis.O2ActualSpectralExistence

open SquareIce.InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.O2FiniteSpectralDensity SquareIce.Analysis.O2CutoffSpectralDensity

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Translation invariance of the Gram matrix of an arbitrary observable. -/
theorem inner_translate_frequency (D : StationaryModel) (V : phaseH D)
    (u v : Frequency) :
    ⟪translateLp D 2 (frequencyLattice u) V,
      translateLp D 2 (frequencyLattice v) V⟫_ℂ =
      ⟪V,translateLp D 2 (frequencyLattice (v-u)) V⟫_ℂ := by
  have h : frequencyLattice (v-u) + frequencyLattice u = frequencyLattice v := by
    apply Prod.ext <;> simp [frequencyLattice,Pi.sub_apply]
  rw [←h,translateLp_add,
    (translateLp D 2 (frequencyLattice u)).inner_map_map]

/-- Representatives on a fundamental domain of the unit torus. -/
def unitRepresentative (x : Torus) : Fin 2 → ℝ :=
  (measurableEquivPiIoc (fun _ : Fin 2 => (0 : ℝ)) x).1

theorem measurable_unitRepresentative : Measurable unitRepresentative :=
  measurable_subtype_coe.comp (measurableEquivPiIoc _).measurable

theorem unitRepresentative_injective : Function.Injective unitRepresentative := by
  intro x y h
  apply (measurableEquivPiIoc (fun _ : Fin 2 => (0 : ℝ))).injective
  exact Subtype.ext h

theorem map_unitRepresentative :
    Measure.map unitRepresentative (volume : Measure Torus) =
      (volume : Measure (Fin 2 → ℝ)).restrict
        {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  let a : Fin 2 → ℝ := fun _ => 0
  change Measure.map (Subtype.val ∘ measurableEquivPiIoc a) _ = _
  rw [← Measure.map_map measurable_subtype_coe (measurableEquivPiIoc a).measurable,
    (measurePreserving_equivPiIoc a).map_eq]
  simpa [a] using
    (map_comap_subtype_coe
      (MeasurableSet.univ_pi' (fun i : Fin 2 => measurableSet_Ioc
        (a := a i) (b := a i + 1))) (volume : Measure (Fin 2 → ℝ)))

theorem torus_volume_singleton (x : Torus) :
    (volume : Measure Torus) {x} = 0 := by
  have hpre : unitRepresentative ⁻¹' {unitRepresentative x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact unitRepresentative_injective.eq_iff
  have h := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ {unitRepresentative x})
    map_unitRepresentative
  rw [Measure.map_apply measurable_unitRepresentative (measurableSet_singleton _),
    hpre, Measure.restrict_apply (measurableSet_singleton _)] at h
  exact h.trans (measure_mono_null Set.inter_subset_left (measure_singleton _))

end
end SquareIce.Analysis.O2ActualSpectralExistence

namespace SquareIce.MassiveMultiplier.MassZeroSpectralStrong

open SquareIce.InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.O2FiniteSpectralDensity SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2ActualSpectralExistence SquareIce.Analysis.O2SpectralExistence
open SquareIce.Components

noncomputable section

/-- Inner-product covariance on torus frequency indices, with no real-valued
or finite-cutoff assumption on the observable. -/
def innerCovariance (D : StationaryModel) (V : phaseH D) : Frequency → ℂ :=
  fun z => ⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ

/-- Positive definiteness is the exact Koopman Gram inequality for any complex
observable. -/
theorem positiveCovariance_innerCovariance (D : StationaryModel) (V : phaseH D) :
    PositiveCovariance (innerCovariance D V) := by
  intro t a
  have he := inner_self_eq_norm_sq (𝕜 := ℂ)
    (∑ z ∈ t, a z • translateLp D 2 (frequencyLattice z) V)
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_translate_frequency] at he
  have hsum :
      (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * innerCovariance D V (v - u)) =
        ∑ x ∈ t, a x * ∑ y ∈ t, conj (a y) * innerCovariance D V (x - y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    ring
  rw [hsum]
  change 0 ≤ RCLike.re (∑ x ∈ t, a x * ∑ y ∈ t,
    conj (a y) * ⟪V, translateLp D 2 (frequencyLattice (x - y)) V⟫_ℂ)
  rw [he]
  exact sq_nonneg _

/-- Hermitian symmetry of the inner-product covariance. -/
theorem innerCovariance_neg (D : StationaryModel) (V : phaseH D) (z : Frequency) :
    innerCovariance D V (-z) = conj (innerCovariance D V z) := by
  have h := inner_translate_frequency D V z 0
  rw [zero_sub] at h
  change ⟪translateLp D 2 (frequencyLattice z) V, translateLp D 2 0 V⟫_ℂ =
    innerCovariance D V (-z) at h
  rw [translateLp_zero] at h
  change innerCovariance D V (-z) = conj (innerCovariance D V z)
  rw [← h]
  change ⟪translateLp D 2 (frequencyLattice z) V, V⟫_ℂ =
    conj (⟪V, translateLp D 2 (frequencyLattice z) V⟫_ℂ)
  rw [inner_conj_symm]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A stationary observable with covariance range `M` has a continuous
spectral density bounded by the covariance at zero times the number of
lattice points in the covariance box. -/
theorem exists_spectralDensity_of_innerCovariance_range (D : StationaryModel)
    (V : phaseH D) (M : ℕ)
    (hzero : ∀ z : Lattice, (M : ℝ) < lInfinityDist 0 z →
      ⟪V, translateLp D 2 z V⟫_ℂ = 0) :
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ (2 * (M : ℝ) + 1) ^ 2 * ‖V‖ ^ 2) ∧
      let ν := (volume : Measure Torus).withDensity fun x => ENNReal.ofReal (g x)
      IsFiniteMeasure ν ∧ (∀ x, ν {x} = 0) ∧
        ∀ z : Lattice, (∫ x, mFourier (latticeFrequency z) x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ := by
  classical
  let s := (centeredFaceBox (0 : Lattice) M).image latticeFrequency
  let c := innerCovariance D V
  let P := covariancePolynomial s c
  have hmem (z : Frequency) : z ∈ s ↔ frequencyLattice z ∈ centeredFaceBox 0 M := by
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
  have hfar (z : Frequency) (hz : z ∉ s) : c z = 0 := by
    apply hzero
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
  have hpos : PositiveCovariance c := positiveCovariance_innerCovariance D V
  obtain ⟨ν, hν, hνeq, hcoef⟩ := exists_spectralMeasure_of_finiteCovariance
    s c hfar hpos hs (innerCovariance_neg D V)
  have hn (x : Torus) : 0 ≤ (P x).re :=
    nonneg_covariancePolynomial_of_positiveCovariance s c hfar hpos x
  have hcoefBound (z : Frequency) : ‖c z‖ ≤ ‖V‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans_eq ?_
    simp [pow_two]
  have hg (x : Torus) : (P x).re ≤ (2 * (M : ℝ) + 1) ^ 2 * ‖V‖ ^ 2 := by
    calc
      _ ≤ (s.card : ℝ) * ‖V‖ ^ 2 := re_covariancePolynomial_le s c _ (fun z _ => hcoefBound z) x
      _ = _ := by
        simp [s, Finset.card_image_of_injective _ latticeFrequency_injective]
  refine ⟨fun x => (P x).re, Complex.continuous_re.comp P.continuous, hn, hg, ?_⟩
  rw [← hνeq]
  refine ⟨hν, ?_, ?_⟩
  · intro x
    rw [hνeq]
    exact withDensity_absolutelyContinuous _ _ (torus_volume_singleton x)
  · intro z
    rw [hcoef]
    simp only [c, innerCovariance, frequencyLattice_latticeFrequency]

end
end SquareIce.MassiveMultiplier.MassZeroSpectralStrong
