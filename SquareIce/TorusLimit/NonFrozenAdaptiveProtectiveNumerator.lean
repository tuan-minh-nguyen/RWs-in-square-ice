import SquareIce.TorusLimit.AdaptiveProtectiveCriterion

set_option warningAsError true

/-!
# A supported-atom adaptive protective numerator

A charged protective atom gives an exact local blocking inequality with its
own PMF mass as the coefficient. Unlike the support-only criterion in
`AdaptiveProtectiveCriterion`, this supplies the numerator inequality consumed
by `AdaptiveOrderedPairDecrement` on that fibre. The coefficient is allowed to
vary from fibre to fibre; no all-fibre or volume-uniform estimate is asserted.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumerator

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings

noncomputable section

/-- One atom lying in the protective event supplies a division-free local
blocking bound with exactly its real PMF mass as the coefficient. -/
theorem pmf_toReal_apply_mul_measureReal_le_of_mem
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (O B : Set α) (η : α) (hη : η ∈ B) :
    (μ η).toReal * μ.toMeasure.real O ≤ μ.toMeasure.real B := by
  have hO : μ.toMeasure.real O ≤ 1 := measureReal_le_one
  have hatom : μ.toMeasure.real {η} ≤ μ.toMeasure.real B :=
    measureReal_mono (Set.singleton_subset_iff.mpr hη)
  have heq : μ.toMeasure.real {η} = (μ η).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton μ η (measurableSet_singleton η)]
  calc
    (μ η).toReal * μ.toMeasure.real O ≤ (μ η).toReal * 1 :=
      mul_le_mul_of_nonneg_left hO ENNReal.toReal_nonneg
    _ = (μ η).toReal := mul_one _
    _ = μ.toMeasure.real {η} := heq.symm
    _ ≤ μ.toMeasure.real B := hatom

/-- On an actual adaptive exterior fibre, any protective atom gives the exact
local numerator inequality. Relatedness is used in the companion positivity
theorem below, rather than being silently smuggled into this inequality. -/
theorem adaptiveExterior_atom_mul_measureReal_le_of_mem
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (O E B : Set (ZeroWindingEnvironment n))
    (ω η : ZeroWindingEnvironment n) (hη : η ∈ B ∩ E) :
    ((adaptiveZeroWindingExteriorConditionalLaw summary domain ω) η).toReal *
        (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
          (O ∩ E) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
        (B ∩ E) := by
  exact pmf_toReal_apply_mul_measureReal_le_of_mem _ _ _ _ hη

/-- A related atom has strictly positive real mass in the exact adaptive
fibre. -/
theorem adaptiveExterior_atom_toReal_pos_of_related
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω η : ZeroWindingEnvironment n)
    (hrel : SameAdaptiveZeroWindingExterior summary domain η ω) :
    0 < ((adaptiveZeroWindingExteriorConditionalLaw summary domain ω) η).toReal := by
  exact ENNReal.toReal_pos
    (adaptiveZeroWindingExteriorConditionalLaw_pos hrel).ne'
    (PMF.apply_ne_top _ _)

/-- The supported-atom coefficient is the exact inverse cardinality of its
realized adaptive fibre. In particular this formula makes its possible volume
dependence visible. -/
theorem adaptiveExterior_atom_toReal_eq_inv_card_of_related
    {n : ℕ} [NeZero n] {ι : Type*}
    (summary : ZeroWindingEnvironment n → ι) (domain : ι → Set Lattice)
    (ω η : ZeroWindingEnvironment n)
    (hrel : SameAdaptiveZeroWindingExterior summary domain η ω) :
    ((adaptiveZeroWindingExteriorConditionalLaw summary domain ω) η).toReal =
      (Fintype.card (AdaptiveZeroWindingExteriorFiber summary domain η) : ℝ)⁻¹ := by
  rw [adaptiveZeroWindingExteriorConditionalLaw_apply, if_pos hrel]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]

end

end SquareIce.TorusLimit.NonFrozenAdaptiveProtectiveNumerator
