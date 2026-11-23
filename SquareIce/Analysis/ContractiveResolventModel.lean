/-
Non-vacuity and sharpness test for the ported contractive-resolvent API.

The generic structure `ContractiveResolvent` is inhabited (so the axiom audits of
the other modules are not about an empty type), and in the model case `E = ℂ`,
`G = -c` with `c > 0`, the normalized resolvent satisfies

  `‖α R_α - 1‖ = c / (α + c)`,

hence `α * ‖α R_α - 1‖ → c ≠ 0`.  The `1/α` order in the quantitative rate
theorem is therefore exact in general: it cannot be improved to `o(1/α)` under
the same hypotheses.

This module contains no square-ice mathematics; it is a consistency check on the
ported API only.
-/
import SquareIce.Analysis.ContractiveResolvent
import Mathlib.Analysis.Complex.Basic

open Filter Topology

namespace SquareIce.Analysis.ContractiveResolventAPI

noncomputable section

/-- Scalar operators on `ℂ`. -/
def scalarOp (z : ℂ) : ℂ →L[ℂ] ℂ := z • ContinuousLinearMap.id ℂ ℂ

lemma scalarOp_apply (z y : ℂ) : scalarOp z y = z * y := by
  simp [scalarOp]

lemma scalarOp_norm (z : ℂ) : ‖scalarOp z‖ = ‖z‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
    rw [scalarOp_apply, norm_mul]
  · have h := ContinuousLinearMap.le_opNorm (scalarOp z) (1 : ℂ)
    rw [scalarOp_apply, norm_one, mul_one] at h
    simpa using h

variable (c : ℝ)

/-- The model resolvent `(α + c)⁻¹ • 1` on `ℂ`, corresponding to the bounded
generator `G = -c`. -/
def modelOperator (α : PositiveShift) : ℂ →L[ℂ] ℂ :=
  scalarOp ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ)

/-- The model family is a genuine contractive resolvent family. -/
def modelResolvent (hc : 0 < c) : ContractiveResolvent ℂ ℂ where
  operator := modelOperator c
  resolvent_identity := by
    intro α β
    have hα0 : (0 : ℝ) < (α : ℝ) := α.property
    have hβ0 : (0 : ℝ) < (β : ℝ) := β.property
    have hα : (0 : ℝ) < (α : ℝ) + c := by linarith
    have hβ : (0 : ℝ) < (β : ℝ) + c := by linarith
    have hreal : ((α : ℝ) + c)⁻¹ - ((β : ℝ) + c)⁻¹ =
        ((β : ℝ) - (α : ℝ)) * (((α : ℝ) + c)⁻¹ * ((β : ℝ) + c)⁻¹) := by
      have h1 : ((α : ℝ) + c) ≠ 0 := hα.ne'
      have h2 : ((β : ℝ) + c) ≠ 0 := hβ.ne'
      field_simp
      ring
    have hcast : ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) - ((((β : ℝ) + c)⁻¹ : ℝ) : ℂ) =
        (((β : ℝ) - (α : ℝ) : ℝ) : ℂ) *
          (((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) * ((((β : ℝ) + c)⁻¹ : ℝ) : ℂ)) := by
      simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_inj]
      have h1 : ((α : ℝ) + c) ≠ 0 := hα.ne'
      have h2 : ((β : ℝ) + c) ≠ 0 := hβ.ne'
      field_simp
      ring
    apply ContinuousLinearMap.ext
    intro y
    simp only [modelOperator, scalarOp_apply, sub_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rw [show ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) * y -
          ((((β : ℝ) + c)⁻¹ : ℝ) : ℂ) * y =
        (((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) - ((((β : ℝ) + c)⁻¹ : ℝ) : ℂ)) * y from by ring,
      hcast]
    ac_rfl
  opNorm_le_inv := by
    intro α
    have hα : (0 : ℝ) < (α : ℝ) := α.property
    have hc' : (0 : ℝ) < (α : ℝ) + c := by linarith
    rw [modelOperator, scalarOp_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc')]
    exact inv_anti₀ hα (by linarith)
  denseRange := by
    intro α
    have hα : (0 : ℝ) < (α : ℝ) := α.property
    have hc' : (0 : ℝ) < (α : ℝ) + c := by linarith
    have hne : ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_inv]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hc'.ne')
    have hsurj : Function.Surjective (modelOperator c α) := by
      intro y
      refine ⟨(((((α : ℝ) + c)⁻¹ : ℝ) : ℂ))⁻¹ * y, ?_⟩
      rw [modelOperator, scalarOp_apply, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    exact hsurj.denseRange

/-- The exact normalized-resolvent identity of the model family. -/
theorem model_scaledOperator_sub_id (hc : 0 < c) (α : PositiveShift) :
    (α : ℂ) • (modelResolvent c hc).operator α - ContinuousLinearMap.id ℂ ℂ =
      scalarOp ((((α : ℝ) * ((α : ℝ) + c)⁻¹ - 1 : ℝ)) : ℂ) := by
  have hα : (0 : ℝ) < (α : ℝ) := α.property
  have hc' : (0 : ℝ) < (α : ℝ) + c := by linarith
  have hcast : (α : ℂ) * ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) - 1 =
      ((((α : ℝ) * ((α : ℝ) + c)⁻¹ - 1 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  apply ContinuousLinearMap.ext
  intro y
  simp only [modelResolvent, modelOperator, scalarOp_apply, sub_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.id_apply]
  have hstep : (α : ℂ) * (((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) * y) - y =
      ((α : ℂ) * ((((α : ℝ) + c)⁻¹ : ℝ) : ℂ) - 1) * y := by ring
  rw [hstep, hcast]

/-- Norm form: `‖α R_α - 1‖ = c / (α + c)`. -/
theorem model_opNorm_scaledOperator_sub_id (hc : 0 < c) (α : PositiveShift) :
    ‖(α : ℂ) • (modelResolvent c hc).operator α - ContinuousLinearMap.id ℂ ℂ‖ =
      c * ((α : ℝ) + c)⁻¹ := by
  have hα : (0 : ℝ) < (α : ℝ) := α.property
  have hc' : (0 : ℝ) < (α : ℝ) + c := by linarith
  have hr : (0 : ℝ) < ((α : ℝ) + c)⁻¹ := inv_pos.mpr hc'
  rw [model_scaledOperator_sub_id c hc α, scalarOp_norm, Complex.norm_real,
    Real.norm_eq_abs]
  have hval : (α : ℝ) * ((α : ℝ) + c)⁻¹ - 1 = -(((α : ℝ) + c)⁻¹ * c) := by
    have h1 : ((α : ℝ) + c) ≠ 0 := hc'.ne'
    field_simp
    ring
  rw [hval, abs_neg, abs_of_pos (mul_pos hr hc), mul_comm]

/-- The `1/α` order is exact: `α ‖α R_α - 1‖ → c ≠ 0`. -/
theorem model_rate_tendsto (hc : 0 < c) :
    Tendsto (fun α : PositiveShift =>
      (α : ℝ) * ‖(α : ℂ) • (modelResolvent c hc).operator α -
        ContinuousLinearMap.id ℂ ℂ‖) atTop (nhds c) := by
  have hfun : ∀ α : PositiveShift, (α : ℝ) *
      ‖(α : ℂ) • (modelResolvent c hc).operator α -
        ContinuousLinearMap.id ℂ ℂ‖ = c * ((1 + c * (α : ℝ)⁻¹)⁻¹) := by
    intro α
    have hα : (0 : ℝ) < (α : ℝ) := α.property
    have hc' : (0 : ℝ) < (α : ℝ) + c := by linarith
    rw [model_opNorm_scaledOperator_sub_id c hc α]
    have h1 : ((α : ℝ) + c) ≠ 0 := hc'.ne'
    have h2 : (α : ℝ) ≠ 0 := hα.ne'
    field_simp
  have hlim : Tendsto (fun α : PositiveShift => c * ((1 + c * (α : ℝ)⁻¹)⁻¹))
      atTop (nhds c) := by
    have h : Tendsto (fun α : PositiveShift => c * ((1 + c * (α : ℝ)⁻¹)⁻¹))
        atTop (nhds (c * (1 + c * 0)⁻¹)) := by
      refine Tendsto.const_mul c ?_
      refine Tendsto.inv₀ ?_ ?_
      · have h := tendsto_const_mul_positiveShift_inv_atTop_zero c
        simpa using tendsto_const_nhds.add h
      · norm_num
    simpa using h
  rw [show (fun α : PositiveShift => (α : ℝ) *
      ‖(α : ℂ) • (modelResolvent c hc).operator α -
        ContinuousLinearMap.id ℂ ℂ‖) =
      (fun α : PositiveShift => c * ((1 + c * (α : ℝ)⁻¹)⁻¹)) from funext hfun]
  exact hlim

#print axioms scalarOp_norm
#print axioms model_scaledOperator_sub_id
#print axioms model_opNorm_scaledOperator_sub_id
#print axioms model_rate_tendsto

end
end SquareIce.Analysis.ContractiveResolventAPI
