import Mathlib.MeasureTheory.Function.L2Space
import SquareIce.Analysis.FiniteCell.CellGrid

/-! # Integrability on the weighted finite edge space -/

open MeasureTheory InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal

namespace SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

open SquareIce.CellGrid SquareIce.CellGrid.Rect

noncomputable section

/-- Coordinate a.e. strong measurability gives a.e. strong measurability of a
finite weighted edge field, despite its project-specific inner product. -/
theorem aestronglyMeasurable_edgeField_of_coordinates
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (U : Rect)
    (F : α → EdgeField U)
    (hF : ∀ e, AEStronglyMeasurable (fun a => F a e) μ) :
    AEStronglyMeasurable F μ := by
  let b := stdOrthonormalBasis ℝ (EdgeField U)
  have heq : F = fun a => ∑ i, inner ℝ (b i) (F a) • b i := by
    funext a
    exact (b.sum_repr' (F a)).symm
  rw [heq]
  have hsum : AEStronglyMeasurable
      (∑ i, fun a => inner ℝ (b i) (F a) • b i) μ := by
    apply Finset.aestronglyMeasurable_sum
    intro i _hi
    have hcoeff : AEStronglyMeasurable (fun a => inner ℝ (b i) (F a)) μ := by
      simp only [inner_eq_edgeInner, edgeInner]
      apply AEStronglyMeasurable.const_mul
      have he : AEStronglyMeasurable
          (∑ e : Edge U, fun x => edgeWeight U e * b i e * F x e) μ := by
        apply Finset.aestronglyMeasurable_sum
        intro e _he
        simpa only [mul_assoc] using
          (hF e).const_mul (edgeWeight U e * b i e)
      simpa only [Finset.sum_fn] using he
    exact hcoeff.smul aestronglyMeasurable_const
  simpa only [Finset.sum_fn] using hsum

/-- Evaluation of an a.e.-strongly-measurable weighted edge field. -/
theorem aestronglyMeasurable_edgeField_apply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Rect}
    {F : α → EdgeField U} (hF : AEStronglyMeasurable F μ) (e : Edge U) :
    AEStronglyMeasurable (fun a => F a e) μ := by
  let ev : EdgeField U →ₗ[ℝ] ℝ :=
    { toFun := fun H => H e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ev.continuous_of_finiteDimensional.comp_aestronglyMeasurable hF

/-- A finite-weight sum turns coordinate `L²` into integrability of the exact
weighted norm square. -/
theorem integrable_edgeField_norm_sq_of_memLp_two
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (U : Rect)
    (F : α → EdgeField U) (hF : ∀ e, MemLp (fun a => F a e) 2 μ) :
    Integrable (fun a => ‖F a‖ ^ 2) μ := by
  have hsum : Integrable (fun a => (area U)⁻¹ * ∑ e : Edge U,
      edgeWeight U e * F a e * F a e) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro e _he
    have hi := (hF e).integrable_sq.const_mul (edgeWeight U e)
    simpa only [pow_two, mul_assoc] using hi
  simpa only [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy] using hsum

theorem memLp_edgeField_two_of_coordinates {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (U : Rect) (F : α → EdgeField U) (hF : ∀ e, MemLp (fun a => F a e) 2 μ) :
    MemLp F 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_edgeField_of_coordinates U F fun e => (hF e).1)).2
    (integrable_edgeField_norm_sq_of_memLp_two μ U F hF)

/-- Coordinate `L⁴` control suffices for weighted norm-square integrability. -/
theorem integrable_edgeField_norm_sq_of_memLp_four
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (U : Rect) (F : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    Integrable (fun a => ‖F a‖ ^ 2) μ :=
  integrable_edgeField_norm_sq_of_memLp_two μ U F
    (fun e => (hF e).mono_exponent (by norm_num))

end
end SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
