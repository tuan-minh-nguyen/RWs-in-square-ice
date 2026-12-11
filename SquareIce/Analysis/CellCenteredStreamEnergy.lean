import SquareIce.Analysis.CellGridPerturbation
import SquareIce.Analysis.CellCutoffExpectation

/-! # Energy after adding a conditionally centred stream -/

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace SquareIce.CellGrid.Rect

open SquareIce.FiniteCell.ShortInterval

noncomputable section

private def faceALinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceA U v x, fun v w => faceA_add U v w x⟩,
    fun c v => faceA_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

private def faceBLinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceB U v x, fun v w => faceB_add U v w x⟩,
    fun c v => faceB_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- The cross term with the added stream has zero expectation when the
potential field and the old residual are measurable under the conditioning. -/
theorem integral_inner_streamOperator_eq_zero_of_condExp
    (U : Rect) {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (h : Ω → Face U → ℝ) (F R : Ω → EdgeField U)
    (hF : StronglyMeasurable[m] F) (hR : StronglyMeasurable[m] R)
    (hInt : ∀ x : Face U, Integrable (fun ω => h ω x) μ)
    (hmom : ∀ x : Face U, Integrable (fun ω => h ω x *
      (faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x)) μ)
    (hcenter : ∀ x : Face U, μ[(fun ω => h ω x) | m] =ᵐ[μ] 0) :
    (∫ ω, inner ℝ (R ω) (streamOperator U (h ω) (F ω)) ∂μ) = 0 := by
  let L (x : Face U) (ω : Ω) :=
    faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x
  have hL (x : Face U) : StronglyMeasurable[m] (L x) := by
    exact (((faceALinear U x).continuous.comp_stronglyMeasurable hR).mul
      ((faceBLinear U x).continuous.comp_stronglyMeasurable hF)).sub
        (((faceBLinear U x).continuous.comp_stronglyMeasurable hR).mul
          ((faceALinear U x).continuous.comp_stronglyMeasurable hF))
  have hz (x : Face U) : (∫ ω, h ω x * L x ω ∂μ) = 0 := by
    simpa only [setIntegral_univ] using
      setIntegral_mul_eq_zero_of_condExp_eq_zero (μ := μ) hm
        (G := Set.univ) MeasurableSet.univ (hL x) (hInt x)
        (hmom x).restrict (hcenter x)
  simp_rw [streamOperator_inner, streamForm]
  change (∫ ω, -(2 / area U) * ∑ x : Face U, h ω x * L x ω ∂μ) = 0
  have hi (x : Face U) (_ : x ∈ Finset.univ) : Integrable (fun ω => h ω x * L x ω) μ := hmom x
  rw [integral_const_mul, integral_finsetSum Finset.univ hi]
  simp_rw [hz, Finset.sum_const_zero, mul_zero]

/-- The energy of the original residual plus the second moment of the
added stream term is exactly the expected energy at the new cutoff. -/
theorem integral_residualEnergy_add_stream_of_condExp
    (U : Rect) {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (g h : Ω → Face U → ℝ) (F J : Ω → EdgeField U) :
    let R ω := J ω - streamOperator U (g ω) (F ω)
    let B ω := streamOperator U (h ω) (F ω)
    StronglyMeasurable[m] F → StronglyMeasurable[m] R →
    MemLp R 2 μ → MemLp B 2 μ →
    (∀ x : Face U, Integrable (fun ω => h ω x) μ) →
    (∀ x : Face U, Integrable (fun ω => h ω x *
      (faceA U (R ω) x * faceB U (F ω) x - faceB U (R ω) x * faceA U (F ω) x)) μ) →
    (∀ x : Face U, μ[(fun ω => h ω x) | m] =ᵐ[μ] 0) →
    (∫ ω, ‖J ω - streamOperator U (fun x => g ω x + h ω x) (F ω)‖ ^ 2 ∂μ) =
      (∫ ω, ‖R ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
  intro R B hF hR hR₂ hB₂ hInt hmom hcenter
  have hc : (∫ ω, inner ℝ (R ω) (B ω) ∂μ) = 0 :=
    integral_inner_streamOperator_eq_zero_of_condExp U hm h F R hF hR hInt hmom hcenter
  have hinner : Integrable (fun ω => inner ℝ (R ω) (B ω)) μ := by
    refine (L2.integrable_inner (hR₂.toLp R) (hB₂.toLp B)).congr ?_
    filter_upwards [hR₂.coeFn_toLp, hB₂.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
  have hRint := hR₂.integrable_norm_pow' (p := 2)
  have hBint := hB₂.integrable_norm_pow' (p := 2)
  have he (ω : Ω) : ‖J ω - streamOperator U (fun x => g ω x + h ω x) (F ω)‖ ^ 2 =
      ‖R ω‖ ^ 2 + ‖B ω‖ ^ 2 - 2 * inner ℝ (R ω) (B ω) := by
    rw [streamOperator_add, LinearMap.add_apply, ← sub_sub]
    change ‖R ω - B ω‖ ^ 2 = _
    rw [norm_sub_sq_real]
    ring
  simp_rw [he]
  have hab : Integrable (fun ω => ‖R ω‖ ^ 2 + ‖B ω‖ ^ 2) μ := hRint.add hBint
  have hc₂ : Integrable (fun ω => 2 * inner ℝ (R ω) (B ω)) μ := hinner.const_mul 2
  rw [integral_sub hab hc₂, integral_add hRint hBint, integral_const_mul, hc, mul_zero, sub_zero]

end
end SquareIce.CellGrid.Rect
