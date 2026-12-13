import SquareIce.Analysis.FiniteCell.CellCenteredStreamEnergy
import SquareIce.Analysis.Contraction.LocalRegularizationMoment

/-! # Expected energy at the two pure scalar trials -/

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace SquareIce.CellGrid.Rect

open SquareIce.FiniteCell.Perturbation

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_norm_sq_eq_norm_toLp_sq
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ) :
    (∫ ω, ‖f ω‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (2 : ℕ))]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hw
  rw [hw]

private theorem integral_inner_eq_inner_toLp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, inner ℝ (f ω) (g ω) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

variable [IsProbabilityMeasure μ]

/-- Expected pure primal energy. Orthogonality makes the upper band enter
through its second moment, with the remaining error given by the distance
from the projected core and upper-band fields. -/
theorem integral_streamEnergy_purePrimal_le
    (U : Rect) (g : Ω → Face U → ℝ) (p : EdgeField U) (j : Ω → EdgeField U)
    (hp : ‖p‖ ^ 2 = 1) {s : ℝ} (hs : 0 < s)
    (hR : MemLp (fun ω => j ω - streamOperator U (g ω) p) 2 μ)
    (B T : Lp (EdgeField U) 2 μ) (hBT : inner ℝ B T = 0)
    {V H ε : ℝ} (hV : ‖B‖ ^ 2 = V) (hH : ‖T‖ ^ 2 ≤ H) (_hε : 0 ≤ ε)
    (hcut : ‖hR.toLp _ + (B + T)‖ ≤ ε) :
    (∫ ω, streamEnergy s (streamOperator U (g ω))
        ((Real.sqrt s)⁻¹ • p) ((Real.sqrt s)⁻¹ • j ω) ∂μ) ≤
      1 + V / s ^ 2 + (H + 2 * ε * Real.sqrt (V + H) + ε ^ 2) / s ^ 2 := by
  let R := hR.toLp (fun ω => j ω - streamOperator U (g ω) p)
  have hVT : 0 ≤ V + H := by rw [← hV]; exact add_nonneg (sq_nonneg _) ((sq_nonneg _).trans hH)
  have hn : ‖B + T‖ ≤ Real.sqrt (V + H) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_add_sq_real, hBT, hV, mul_zero, add_zero]
    linarith
  have hres : ‖R‖ ≤ Real.sqrt (V + H) + ε := by
    calc
      _ = ‖(R + (B + T)) - (B + T)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖R + (B + T)‖ + ‖B + T‖ := norm_sub_le _ _
      _ ≤ _ := by linarith only [hcut, hn]
  have hr : ‖R‖ ^ 2 ≤ V + H + 2 * ε * Real.sqrt (V + H) + ε ^ 2 := by
    have hk := pow_le_pow_left₀ (norm_nonneg _) hres 2
    nlinarith only [hk, Real.sq_sqrt hVT]
  simp_rw [streamEnergy_purePrimal U _ hs, hp]
  rw [integral_add (integrable_const 1) ((hR.integrable_norm_pow' (p := 2)).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_norm_sq_eq_norm_toLp_sq hR]
  change 1 + s⁻¹ ^ 2 * ‖R‖ ^ 2 ≤ _
  rw [inv_pow]
  calc
    _ ≤ 1 + (s ^ 2)⁻¹ * (V + H + 2 * ε * Real.sqrt (V + H) + ε ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (sq_nonneg s))) _
    _ = _ := by ring

/-- Expected pure flux energy. The gradient error is measured against the
negative projected current. Skewness leaves the fourth-order term as the
expected square of the stream applied to the cutoff gradient. -/
theorem integral_streamEnergy_pureFlux_le
    (U : Rect) (g : Ω → Face U → ℝ) (q : EdgeField U) (f : Ω → EdgeField U)
    (hq : ‖q‖ ^ 2 = 1) {s : ℝ} (hs : 0 < s)
    (hf : MemLp f 2 μ) (hY : MemLp (fun ω => streamOperator U (g ω) q) 2 μ)
    (hK : MemLp (fun ω => streamOperator U (g ω) (f ω)) 2 μ)
    (B : Lp (EdgeField U) 2 μ)
    {V H ε Q : ℝ} (hV : ‖B‖ ^ 2 = V) (_hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hcut : ‖hf.toLp f + B‖ ≤ ε) (hsize : ‖hY.toLp _ - B‖ ≤ H)
    (horth : |inner ℝ B (hY.toLp _ - B)| ≤ ε * ‖B‖)
    (hQ : (∫ ω, ‖streamOperator U (g ω) (f ω)‖ ^ 2 ∂μ) ≤ Q) :
    (∫ ω, streamEnergy s (streamOperator U (g ω))
        ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω)) (Real.sqrt s • q) ∂μ) ≤
      (1 + V / s ^ 2)⁻¹ + (ε ^ 2 + 2 * ε * (H + Real.sqrt V)) / s ^ 2 + Q / s ^ 4 := by
  let F := hf.toLp f
  let Y := hY.toLp (fun ω => streamOperator U (g ω) q)
  have hb : ‖B‖ = Real.sqrt V := by rw [← hV, Real.sqrt_sq (norm_nonneg _)]
  have he : ‖F‖ ^ 2 + 2 * inner ℝ F Y =
      ‖F + B‖ ^ 2 - V + 2 * inner ℝ (F + B) (Y - B) - 2 * inner ℝ B (Y - B) := by
    rw [norm_add_sq_real F B, hV]
    simp only [inner_sub_right, inner_add_left]
    ring
  have hc : inner ℝ (F + B) (Y - B) ≤ ε * H := by
    calc
      _ ≤ |inner ℝ (F + B) (Y - B)| := le_abs_self _
      _ ≤ ‖F + B‖ * ‖Y - B‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul hcut hsize (norm_nonneg _) hε
  have hl : -(ε * ‖B‖) ≤ inner ℝ B (Y - B) := (abs_le.mp horth).1
  have hfit : ‖F‖ ^ 2 + 2 * inner ℝ F Y ≤ -V + (ε ^ 2 + 2 * ε * (H + Real.sqrt V)) := by
    rw [he, ← hb]
    linarith only [hc, hl, pow_le_pow_left₀ (norm_nonneg _) hcut 2]
  have hpair : Integrable (fun ω => inner ℝ (f ω) (streamOperator U (g ω) q)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) F Y).congr ?_
    filter_upwards [hf.coeFn_toLp, hY.coeFn_toLp] with ω h₁ h₂
    change inner ℝ (hf.toLp f ω) (hY.toLp _ ω) = _
    rw [h₁, h₂]
  have h₂ := hf.integrable_norm_pow' (p := 2)
  have h₄ := hK.integrable_norm_pow' (p := 2)
  have ht : 1 - V / s ^ 2 ≤ (1 + V / s ^ 2)⁻¹ := by
    have hVs : 0 ≤ V / s ^ 2 := by rw [← hV]; positivity
    rw [← one_div]
    apply (le_div_iff₀ (by linarith)).2
    nlinarith only [sq_nonneg (V / s ^ 2)]
  simp_rw [streamEnergy_pureFlux U _ hs, hq]
  have hi : Integrable (fun ω => ‖f ω‖ ^ 2 + 2 * inner ℝ (f ω)
      (streamOperator U (g ω) q)) μ := h₂.add (hpair.const_mul 2)
  have h₁' : Integrable (fun ω => s⁻¹ ^ 2 *
      (‖f ω‖ ^ 2 + 2 * inner ℝ (f ω) (streamOperator U (g ω) q))) μ := hi.const_mul _
  have h₄' : Integrable (fun ω => s⁻¹ ^ 4 * ‖streamOperator U (g ω) (f ω)‖ ^ 2) μ :=
    h₄.const_mul _
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have heq :
      (∫ ω, 1 + s⁻¹ ^ 2 * (‖f ω‖ ^ 2 + 2 * inner ℝ (f ω) (streamOperator U (g ω) q)) +
        s⁻¹ ^ 4 * ‖streamOperator U (g ω) (f ω)‖ ^ 2 ∂μ) =
        (∫ ω, 1 + s⁻¹ ^ 2 * (‖f ω‖ ^ 2 + 2 * inner ℝ (f ω) (streamOperator U (g ω) q)) ∂μ) +
          ∫ ω, s⁻¹ ^ 4 * ‖streamOperator U (g ω) (f ω)‖ ^ 2 ∂μ := by
    simpa only [Pi.add_apply] using integral_add (h1.add h₁') h₄'
  rw [heq, integral_add h1 h₁', integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, integral_add h₂ (hpair.const_mul 2), integral_const_mul,
    integral_const_mul, integral_norm_sq_eq_norm_toLp_sq hf, integral_inner_eq_inner_toLp hf hY]
  change 1 + s⁻¹ ^ 2 * (‖F‖ ^ 2 + 2 * inner ℝ F Y) + s⁻¹ ^ 4 * _ ≤ _
  calc
    _ ≤ 1 + s⁻¹ ^ 2 * (-V + (ε ^ 2 + 2 * ε * (H + Real.sqrt V))) + s⁻¹ ^ 4 * Q :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hfit (sq_nonneg _)) _)
        (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ s⁻¹ ^ 4))
    _ = (1 - V / s ^ 2) + (ε ^ 2 + 2 * ε * (H + Real.sqrt V)) / s ^ 2 + Q / s ^ 4 := by
      simp only [inv_pow]
      ring
    _ ≤ _ := add_le_add_left (add_le_add_left ht _) _

end
end SquareIce.CellGrid.Rect
