import SquareIce.Analysis.O2FrequencyLattice
import SquareIce.Analysis.O2SpectralExistence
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

end
end SquareIce.MassiveMultiplier.MassZeroSpectralStrong
