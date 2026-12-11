import SquareIce.Analysis.CellGridPerturbation
import SquareIce.Analysis.CellCutoffExpectation

/-! # Energy after adding a conditionally centred stream -/

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace SquareIce.CellGrid.Rect

open SquareIce.FiniteCell.ShortInterval

noncomputable section

private def faceALinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceA U v x, fun v w => faceA_add U v w x⟩,
    fun c v => faceA_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

private def faceBLinear (U : Rect) (x : Face U) : EdgeField U →L[ℝ] ℝ :=
  (⟨⟨fun v => faceB U v x, fun v w => faceB_add U v w x⟩,
    fun c v => faceB_smul U c v x⟩ : EdgeField U →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- The stream energy is bounded by the facewise products of the stream
and the two edge averages. The bound uses the normalized face sum. -/
theorem streamOperator_norm_sq_le_face_products (U : Rect)
    (g : Face U → ℝ) (F : EdgeField U) :
    ‖streamOperator U g F‖ ^ 2 ≤
      (4 / area U) * ∑ z : Face U, g z ^ 2 * (faceA U F z ^ 2 + faceB U F z ^ 2) := by
  let W := streamOperator U g F
  let a : Face U ⊕ Face U → ℝ := Sum.elim (faceA U W) (faceB U W)
  let b : Face U ⊕ Face U → ℝ :=
    Sum.elim (fun z => g z * faceB U F z) (fun z => -(g z * faceA U F z))
  have hab :
      (∑ i, a i * b i) =
        ∑ z : Face U, g z * (faceA U W z * faceB U F z - faceB U W z * faceA U F z) := by
    simp only [Fintype.sum_sum_type, a, b, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have ha : (∑ i, a i ^ 2) ≤ unnormalizedEnergy U W := by
    simp only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, unnormalizedEnergy_eq]
    exact add_le_add (sum_faceA_sq_le U W) (sum_faceB_sq_le U W)
  let G := ∑ z : Face U, g z ^ 2 * (faceA U F z ^ 2 + faceB U F z ^ 2)
  have hb : (∑ i, b i ^ 2) = G := by
    simp only [G, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Face U ⊕ Face U)) a b
  rw [hb] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right ha hG)
  have hW : ‖W‖ ^ 2 = -(2 / area U) * ∑ i, a i * b i := by
    rw [hab, ← real_inner_self_eq_norm_sq]
    exact streamOperator_inner U g W F
  change ‖W‖ ^ 2 ≤ (4 / area U) * G
  by_cases hz : W = 0
  · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (div_nonneg (by norm_num) (area_pos U).le) hG
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  calc
    ‖W‖ ^ 2 * ‖W‖ ^ 2 = (-(2 / area U)) ^ 2 * (∑ i, a i * b i) ^ 2 := by
      rw [← pow_two, hW, mul_pow]
    _ ≤ (-(2 / area U)) ^ 2 * (unnormalizedEnergy U W * G) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = _ := by
      rw [norm_sq_eq_unnormalizedEnergy U W]
      ring

/-- Pointwise fourth moments bound the expected finite-cell stream energy
uniformly in the side lengths of the cell. -/
theorem integral_streamOperator_norm_sq_le_face_fourth
    (U : Rect) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → Face U → ℝ) (F : Ω → EdgeField U) {G H : ℝ}
    (hg : ∀ z : Face U, MemLp (fun ω => g ω z) 4 μ)
    (hA : ∀ z : Face U, MemLp (fun ω => faceA U (F ω) z) 4 μ)
    (hB : ∀ z : Face U, MemLp (fun ω => faceB U (F ω) z) 4 μ)
    (hg₄ : ∀ z : Face U, (∫ ω, g ω z ^ 4 ∂μ) ≤ G)
    (hA₄ : ∀ z : Face U, (∫ ω, faceA U (F ω) z ^ 4 ∂μ) ≤ H)
    (hB₄ : ∀ z : Face U, (∫ ω, faceB U (F ω) z ^ 4 ∂μ) ≤ H)
    (hm : AEStronglyMeasurable (fun ω => ‖streamOperator U (g ω) (F ω)‖ ^ 2) μ) :
    (∫ ω, ‖streamOperator U (g ω) (F ω)‖ ^ 2 ∂μ) ≤ 8 * Real.sqrt G * Real.sqrt H := by
  have hsquare {u : Ω → ℝ} (hu : MemLp u 4 μ) : MemLp (fun ω => u ω ^ 2) 2 μ := by
    have h := hu.norm_rpow_div (2 : ℝ≥0∞)
    have hp : (4 : ℝ≥0∞) / 2 = 2 := by
      calc
        _ = ENNReal.ofReal (4 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num
        _ = _ := by norm_num
    simpa only [hp, ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
  have hproduct {u v : Ω → ℝ} (hu : MemLp u 4 μ) (hv : MemLp v 4 μ)
      (hu₄ : (∫ ω, u ω ^ 4 ∂μ) ≤ G) (hv₄ : (∫ ω, v ω ^ 4 ∂μ) ≤ H) :
      Integrable (fun ω => u ω ^ 2 * v ω ^ 2) μ ∧
        (∫ ω, u ω ^ 2 * v ω ^ 2 ∂μ) ≤ Real.sqrt G * Real.sqrt H := by
    have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have h₂u := hsquare hu
    have h₂v := hsquare hv
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (f := fun ω => u ω ^ 2) (g := fun ω => v ω ^ 2)
      (ae_of_all μ fun _ => sq_nonneg _) (ae_of_all μ fun _ => sq_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using h₂u)
      (by simpa only [ENNReal.ofReal_ofNat] using h₂v)
    simp only [Real.rpow_two, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, ← Real.sqrt_eq_rpow] at h
    exact ⟨h₂u.integrable_mul h₂v, h.trans (mul_le_mul
      (Real.sqrt_le_sqrt hu₄) (Real.sqrt_le_sqrt hv₄) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  let P (z : Face U) (ω : Ω) :=
    g ω z ^ 2 * (faceA U (F ω) z ^ 2 + faceB U (F ω) z ^ 2)
  have hP (z : Face U) : Integrable (P z) μ ∧
      (∫ ω, P z ω ∂μ) ≤ 2 * (Real.sqrt G * Real.sqrt H) := by
    obtain ⟨ha, ha₄⟩ := hproduct (hg z) (hA z) (hg₄ z) (hA₄ z)
    obtain ⟨hb, hb₄⟩ := hproduct (hg z) (hB z) (hg₄ z) (hB₄ z)
    simp only [P, mul_add]
    refine ⟨ha.add hb, ?_⟩
    rw [integral_add ha hb, two_mul]
    exact add_le_add ha₄ hb₄
  have hsum := (integrable_finsetSum Finset.univ (fun z _ => (hP z).1)).const_mul (4 / area U)
  have hpoint := streamOperator_norm_sq_le_face_products U
  have hi := hsum.mono' hm (ae_of_all μ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint (g ω) (F ω))
  calc
    _ ≤ ∫ ω, (4 / area U) * ∑ z : Face U, P z ω ∂μ :=
      integral_mono hi hsum fun ω => hpoint (g ω) (F ω)
    _ = (4 / area U) * ∑ z : Face U, ∫ ω, P z ω ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun z _ => (hP z).1)]
    _ ≤ (4 / area U) * ∑ _z : Face U, 2 * (Real.sqrt G * Real.sqrt H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => (hP z).2)
        (div_nonneg (by norm_num) (area_pos U).le)
    _ = _ := by
      have hc : (Fintype.card (Face U) : ℝ) = area U := by
        simp [Face, area, Fintype.card_prod]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
      field_simp [area_ne_zero U]
      ring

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
