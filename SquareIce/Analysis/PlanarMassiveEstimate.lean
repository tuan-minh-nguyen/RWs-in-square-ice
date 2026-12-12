import SquareIce.Analysis.PlanarMassiveEnergy

/-! # Estimates for the error in the massive equation -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem integral_sq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → ℝ} (hv : MemLp v 2 μ) :
    Real.sqrt (∫ b, v b ^ 2 ∂μ) = lpNorm v 2 μ := by
  apply (Real.sqrt_eq_iff_eq_sq (integral_nonneg fun _ => sq_nonneg _) lpNorm_nonneg).2
  rw [← toReal_eLpNorm hv.aestronglyMeasurable, ← Lp.norm_toLp v hv,
    SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < 2)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact integral_congr_ae (hv.coeFn_toLp.symm.fun_comp (fun x => x ^ 2))

variable {D : StationaryModel} {U : Rect} {W Z : Ω → Vertex U → ℝ}
theorem massive_vertex_error_le {m ν B : ℝ} (hm : 0 < m) (hν : 0 < ν)
    (hW : VertexL2 D U W) (hZ : VertexL2 D U Z)
    (hB : m * (∫ b, vertexInner U (Z b) (Z b) ∂law D) ≤ B) :
    m * |∫ b, vertexInner U (W b) (Z b) ∂law D| ≤
      Real.sqrt B * Real.sqrt (massiveEnergy D U m ν W) := by
  have h₁ : m * (∫ b, vertexInner U (W b) (W b) ∂law D) ≤ massiveEnergy D U m ν W :=
    le_add_of_nonneg_right (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (abs_integral_vertexInner_le_sqrt D U hW hZ) hm.le).trans ?_
  refine le_trans ?_ (mul_le_mul (Real.sqrt_le_sqrt hB) (Real.sqrt_le_sqrt h₁)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul hm.le, Real.sqrt_mul hm.le]
  apply le_of_eq
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hm.le]
  ring

theorem massive_gradient_error_le {m ν B : ℝ} (hm : 0 < m) (hν : 0 < ν)
    (hW : VertexL2 D U W) {F : Ω → EdgeField U}
    (hF : MemLp (fun b => ‖F b‖) 2 (law D))
    (hB : lpNorm (fun b => ‖F b‖) 2 (law D) ≤ B) :
    |∫ b, inner ℝ (gradient U (W b)) (F b) ∂law D| ≤
      (B / Real.sqrt ν) * Real.sqrt (massiveEnergy D U m ν W) := by
  have hi : Integrable (fun b => ‖gradient U (W b)‖ * ‖F b‖) (law D) :=
    hW.gradNorm.integrable_mul hF
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun _ => norm_inner_le_norm _ _)).trans ?_
  refine ((le_abs_self _).trans (abs_integral_mul_le_lpNorm_two hW.gradNorm hF)).trans ?_
  have h₁ : ν * (∫ b, ‖gradient U (W b)‖ ^ 2 ∂law D) ≤ massiveEnergy D U m ν W :=
    le_add_of_nonneg_left (mul_nonneg hm.le (integral_nonneg fun _ => vertexInner_nonneg _ _))
  have h₂ := Real.sqrt_le_sqrt h₁
  rw [Real.sqrt_mul hν.le, integral_sq_sqrt hW.gradNorm] at h₂
  refine (mul_le_mul_of_nonneg_left hB lpNorm_nonneg).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂
    (div_nonneg (lpNorm_nonneg.trans hB) (Real.sqrt_nonneg _)))
  exact le_of_eq (by have := Real.sqrt_pos.mpr hν; field_simp)

theorem massive_test_norm_le (U : Rect) {r s ν : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν)
    {v : Ω → ℝ} (hv : MemLp v 2 (law D)) :
    lpNorm v 2 (law D) ≤ (r * s) * Real.sqrt
      (massiveEnergy D U ((r : ℝ)^2 * s^2)⁻¹ ν (massiveTest U v)) := by
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ : (r ^ 2 * s ^ 2)⁻¹ * (∫ b, vertexInner U (massiveTest U v b)
      (massiveTest U v b) ∂law D) ≤
      massiveEnergy D U (r ^ 2 * s ^ 2)⁻¹ ν (massiveTest U v) :=
    le_add_of_nonneg_right (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))
  rw [integral_massiveTest_vertex U hv] at h₁
  rw [mul_pow, Real.sq_sqrt (massiveEnergy_nonneg D U (by positivity) hν), mul_pow,
      ← integral_sq_sqrt hv, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact (inv_mul_le_iff₀ (by positivity)).mp h₁

theorem massive_vertex_pairing_le (hW : VertexL2 D U W)
    {v : Ω → ℝ} (hv : MemLp v 2 (law D)) :
    |∫ b, vertexInner U (W b) (massiveTest U v b) ∂law D| ≤
      Real.sqrt (∫ b, vertexInner U (W b) (W b) ∂law D) * lpNorm v 2 (law D) := by
  have he := abs_integral_vertexInner_le_sqrt D U hW (VertexL2.massiveTest U hv)
  rw [integral_massiveTest_vertex U hv, integral_sq_sqrt hv] at he
  exact he

end
end SquareIce.FiniteCell.ShortInterval
