/-
Adapted from MarkovProcess/Semigroup/PositiveShift.lean,
MarkovProcess/Semigroup/DenseCoreConvergence.lean, and
MarkovProcess/Semigroup/ContractiveResolvent.lean.

Upstream: https://github.com/scottnarmstrong/MarkovProcess
Commit: 666cda029098a1106914fc9fa7abd1727573284a
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Upstream authors: Scott Armstrong.

Changes for this port: plain Lean 4.33.1 imports replace the Lean 4.35
module/public syntax; the real scalar field is generalized to `RCLike`, with
explicit real-to-scalar casts in the resolvent identity. Specializing `𝕜 := ℝ`
recovers the upstream statements. Names are placed in a project-local namespace.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Contractive resolvent families over an `RCLike` scalar field

A positive-mass resolvent identity, the Hille--Yosida norm bound, and dense
range suffice for commutation and strong convergence of `α R_α` to the identity.
No semigroup is assumed.
-/

open Filter Topology

namespace SquareIce.Analysis.ContractiveResolventAPI

/-- Positive real parameters, ordered by their underlying real values. -/
abbrev PositiveShift := Set.Ioi (0 : ℝ)

/-- Positive parameters tend to infinity in the ambient real line. -/
theorem tendsto_positiveShift_coe_atTop :
    Tendsto (fun α : PositiveShift ↦ (α : ℝ)) atTop atTop := by
  exact (tendsto_comp_val_Ioi_atTop (a := (0 : ℝ))).2 tendsto_id

/-- The inverse of a positive parameter tends to zero as the parameter tends to infinity. -/
theorem tendsto_positiveShift_inv_atTop_zero :
    Tendsto (fun α : PositiveShift ↦ (α : ℝ)⁻¹) atTop (nhds 0) := by
  exact (tendsto_comp_val_Ioi_atTop (a := (0 : ℝ))).2 tendsto_inv_atTop_zero

/-- A fixed real constant times the inverse parameter tends to zero. -/
theorem tendsto_const_mul_positiveShift_inv_atTop_zero (C : ℝ) :
    Tendsto (fun α : PositiveShift ↦ C * (α : ℝ)⁻¹) atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := C)).mul tendsto_positiveShift_inv_atTop_zero

/-- A nonnegative quantity tends to zero if its square is bounded by a quantity
that tends to zero. -/
theorem tendsto_zero_of_nonneg_sq_le {ι : Type*} {l : Filter ι}
    {e r : ι → ℝ}
    (he : ∀ i, 0 ≤ e i)
    (her : ∀ i, (e i) ^ 2 ≤ r i)
    (hr : Tendsto r l (nhds 0)) :
    Tendsto e l (nhds 0) := by
  rw [Metric.tendsto_nhds] at hr ⊢
  intro ε hε
  filter_upwards [hr (ε ^ 2) (sq_pos_of_pos hε)] with i hi
  have he_sq_lt : (e i) ^ 2 < ε ^ 2 := by
    calc
      (e i) ^ 2 ≤ r i := her i
      _ ≤ |r i| := le_abs_self (r i)
      _ = dist (r i) 0 := by rw [Real.dist_eq, sub_zero]
      _ < ε ^ 2 := hi
  have he_lt : e i < ε := (sq_lt_sq₀ (he i) hε.le).1 he_sq_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he i)]
  exact he_lt

/-- A family of continuous linear contractions that converges to the identity
on the range of a dense continuous linear map converges to the identity everywhere. -/
theorem tendsto_of_denseRange_of_opNorm_le_one
    {𝕜 : Type*} [RCLike 𝕜]
    {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} (T : ι → E →L[𝕜] E) (D : F →L[𝕜] E)
    (hT : ∀ i, ‖T i‖ ≤ 1) (hD : DenseRange D)
    (hcore : ∀ v, Tendsto (fun i ↦ T i (D v)) l (nhds (D v))) :
    ∀ f, Tendsto (fun i ↦ T i f) l (nhds f) := by
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv⟩ := hD.exists_dist_lt f (div_pos hε (by norm_num : (0 : ℝ) < 3))
  have hv' : dist (D v) f < ε / 3 := by
    rw [dist_comm]
    exact hv
  have hcore_eventually : ∀ᶠ i in l, dist (T i (D v)) (D v) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hcore v)) (ε / 3) (div_pos hε (by norm_num))
  filter_upwards [hcore_eventually] with i hi
  have hcontract : dist (T i f) (T i (D v)) ≤ dist f (D v) := by
    calc
      dist (T i f) (T i (D v)) ≤ ‖T i‖ * dist f (D v) := (T i).dist_le_opNorm f (D v)
      _ ≤ 1 * dist f (D v) :=
        mul_le_mul_of_nonneg_right (hT i) dist_nonneg
      _ = dist f (D v) := one_mul _
  calc
    dist (T i f) f ≤ dist (T i f) (T i (D v)) + dist (T i (D v)) f :=
      dist_triangle _ _ _
    _ ≤ dist (T i f) (T i (D v)) +
        (dist (T i (D v)) (D v) + dist (D v) f) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ dist f (D v) + (dist (T i (D v)) (D v) + dist (D v) f) :=
      add_le_add hcontract le_rfl
    _ < ε / 3 + (ε / 3 + ε / 3) := by
      exact add_lt_add hv (add_lt_add hi hv')
    _ = ε := by ring

/-- Pointwise Cauchy convergence on the range of a dense continuous linear map
extends to the whole space for a sequence of contractions. -/
theorem cauchySeq_of_denseRange_of_opNorm_le_one
    {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : ℕ → E →L[𝕜] E) (D : F →L[𝕜] E)
    (hT : ∀ n, ‖T n‖ ≤ 1) (hD : DenseRange D)
    (hcore : ∀ v, CauchySeq (fun n ↦ T n (D v))) :
    ∀ x, CauchySeq (fun n ↦ T n x) := by
  intro x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨v, hv⟩ := hD.exists_dist_lt x (div_pos hε (by norm_num : (0 : ℝ) < 3))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcore v) (ε / 3)
    (div_pos hε (by norm_num))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_contract : dist (T m x) (T m (D v)) ≤ dist x (D v) := by
    calc
      dist (T m x) (T m (D v)) ≤ ‖T m‖ * dist x (D v) := (T m).dist_le_opNorm x (D v)
      _ ≤ 1 * dist x (D v) := mul_le_mul_of_nonneg_right (hT m) dist_nonneg
      _ = dist x (D v) := one_mul _
  have hn_contract : dist (T n (D v)) (T n x) ≤ dist (D v) x := by
    calc
      dist (T n (D v)) (T n x) ≤ ‖T n‖ * dist (D v) x := (T n).dist_le_opNorm (D v) x
      _ ≤ 1 * dist (D v) x := mul_le_mul_of_nonneg_right (hT n) dist_nonneg
      _ = dist (D v) x := one_mul _
  have hv' : dist (D v) x < ε / 3 := by
    rw [dist_comm]
    exact hv
  calc
    dist (T m x) (T n x) ≤ dist (T m x) (T m (D v)) + dist (T m (D v)) (T n x) :=
      dist_triangle _ _ _
    _ ≤ dist (T m x) (T m (D v)) +
        (dist (T m (D v)) (T n (D v)) + dist (T n (D v)) (T n x)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by
      exact add_lt_add (lt_of_le_of_lt hm_contract hv)
        (add_lt_add (hN m hm n hn) (lt_of_le_of_lt hn_contract hv'))
    _ = ε := by ring

/-- A resolvent family with the contraction bound and dense range needed for
normalization at large positive shifts. -/
structure ContractiveResolvent (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  operator : PositiveShift → E →L[𝕜] E
  /-- `R_α - R_β = (β - α) R_α R_β`. -/
  resolvent_identity : ∀ α β,
    operator α - operator β =
      (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) • ((operator α).comp (operator β))
  opNorm_le_inv : ∀ α, ‖operator α‖ ≤ (α : ℝ)⁻¹
  denseRange : ∀ α, DenseRange (operator α)

namespace ContractiveResolvent

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The normalized resolvent `α R_α`. -/
def scaledOperator (R : ContractiveResolvent 𝕜 E) (α : PositiveShift) : E →L[𝕜] E :=
  (α : 𝕜) • R.operator α

/-- The normalized resolvent is a contraction in operator norm. -/
theorem opNorm_scaledOperator_le_one (R : ContractiveResolvent 𝕜 E) (α : PositiveShift) :
    ‖R.scaledOperator α‖ ≤ 1 := by
  have hα : 0 ≤ (α : ℝ) := α.property.le
  calc
    ‖R.scaledOperator α‖ ≤ ‖(α : 𝕜)‖ * ‖R.operator α‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = (α : ℝ) * ‖R.operator α‖ := by simp [abs_of_nonneg hα]
    _ ≤ (α : ℝ) * (α : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (R.opNorm_le_inv α) hα
    _ = 1 := mul_inv_cancel₀ α.property.ne'

/-- Pointwise contraction of the normalized resolvent. -/
theorem norm_scaledOperator_apply_le (R : ContractiveResolvent 𝕜 E)
    (α : PositiveShift) (x : E) :
    ‖R.scaledOperator α x‖ ≤ ‖x‖ := by
  calc
    ‖R.scaledOperator α x‖ ≤ ‖R.scaledOperator α‖ * ‖x‖ :=
      R.scaledOperator α |>.le_opNorm x
    _ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right (R.opNorm_scaledOperator_le_one α) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

/-- Resolvents at two positive shifts commute. -/
theorem operator_comm (R : ContractiveResolvent 𝕜 E) (α β : PositiveShift) :
    (R.operator α).comp (R.operator β) =
      (R.operator β).comp (R.operator α) := by
  by_cases hαβ : (α : ℝ) = (β : ℝ)
  · have : α = β := Subtype.ext hαβ
    subst β
    rfl
  · have hβα : (β : ℝ) - (α : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hαβ)
    have hβα' : (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr hβα
    apply (smul_right_injective (E →L[𝕜] E) hβα')
    calc
      (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) • ((R.operator α).comp (R.operator β)) =
          R.operator α - R.operator β := (R.resolvent_identity α β).symm
      _ = (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) • ((R.operator β).comp (R.operator α)) := by
        calc
          R.operator α - R.operator β = -(R.operator β - R.operator α) := by abel
          _ = -((((α : ℝ) - (β : ℝ) : ℝ) : 𝕜) •
                ((R.operator β).comp (R.operator α))) := by
            rw [R.resolvent_identity β α]
          _ = (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) •
                ((R.operator β).comp (R.operator α)) := by
            have h : (((α : ℝ) - (β : ℝ) : ℝ) : 𝕜) =
                -(((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) := by
              rw [show (α : ℝ) - (β : ℝ) = -((β : ℝ) - (α : ℝ)) by ring]
              simp
            rw [h, neg_smul, neg_neg]

/-- The resolvent identity arranged as the core normalization formula. -/
theorem scaledOperator_apply_sub_on_range (R : ContractiveResolvent 𝕜 E)
    (α β : PositiveShift) (y : E) :
    R.scaledOperator α (R.operator β y) - R.operator β y =
      R.operator α ((β : 𝕜) • R.operator β y - y) := by
  have h := DFunLike.congr_fun (R.resolvent_identity α β) y
  change
    R.operator α y - R.operator β y =
      (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) • R.operator α (R.operator β y) at h
  change
    (α : 𝕜) • R.operator α (R.operator β y) - R.operator β y =
      R.operator α ((β : 𝕜) • R.operator β y - y)
  rw [map_sub, map_smul]
  change
    (α : 𝕜) • R.operator α (R.operator β y) - R.operator β y =
      (β : 𝕜) • R.operator α (R.operator β y) - R.operator α y
  calc
    (α : 𝕜) • R.operator α (R.operator β y) - R.operator β y =
        (α : 𝕜) • R.operator α (R.operator β y) +
          (R.operator α y - R.operator β y) - R.operator α y := by abel
    _ = (α : 𝕜) • R.operator α (R.operator β y) +
          (((β : ℝ) - (α : ℝ) : ℝ) : 𝕜) • R.operator α (R.operator β y) -
            R.operator α y := by rw [h]
    _ = (β : 𝕜) • R.operator α (R.operator β y) - R.operator α y := by
      push_cast
      module

/-- Normalization converges on the range of any fixed resolvent. -/
theorem tendsto_scaledOperator_apply_on_range (R : ContractiveResolvent 𝕜 E)
    (μ : PositiveShift) (y : E) :
    Tendsto (fun α : PositiveShift ↦ R.scaledOperator α (R.operator μ y))
      atTop (nhds (R.operator μ y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ α : PositiveShift,
      ‖R.scaledOperator α (R.operator μ y) - R.operator μ y‖ ≤
        ‖(μ : 𝕜) • R.operator μ y - y‖ * (α : ℝ)⁻¹ := by
    intro α
    rw [R.scaledOperator_apply_sub_on_range α μ y]
    calc
      ‖R.operator α ((μ : 𝕜) • R.operator μ y - y)‖ ≤
          ‖R.operator α‖ * ‖(μ : 𝕜) • R.operator μ y - y‖ :=
        (R.operator α).le_opNorm _
      _ ≤ (α : ℝ)⁻¹ * ‖(μ : 𝕜) • R.operator μ y - y‖ :=
        mul_le_mul_of_nonneg_right (R.opNorm_le_inv α) (norm_nonneg _)
      _ = ‖(μ : 𝕜) • R.operator μ y - y‖ * (α : ℝ)⁻¹ := mul_comm _ _
  simpa only [dist_eq_norm] using
    squeeze_zero (fun α => norm_nonneg _) hbound
      (tendsto_const_mul_positiveShift_inv_atTop_zero
        ‖(μ : 𝕜) • R.operator μ y - y‖)

/-- The normalized resolvents converge strongly to the identity. -/
theorem tendsto_scaledOperator_apply (R : ContractiveResolvent 𝕜 E) (x : E) :
    Tendsto (fun α : PositiveShift ↦ R.scaledOperator α x) atTop (nhds x) := by
  exact tendsto_of_denseRange_of_opNorm_le_one
    R.scaledOperator (R.operator ⟨1, by norm_num⟩)
    R.opNorm_scaledOperator_le_one (R.denseRange ⟨1, by norm_num⟩)
    (R.tendsto_scaledOperator_apply_on_range ⟨1, by norm_num⟩) x

end ContractiveResolvent

#print axioms tendsto_of_denseRange_of_opNorm_le_one
#print axioms cauchySeq_of_denseRange_of_opNorm_le_one
#print axioms ContractiveResolvent.operator_comm
#print axioms ContractiveResolvent.opNorm_scaledOperator_le_one
#print axioms ContractiveResolvent.tendsto_scaledOperator_apply

end SquareIce.Analysis.ContractiveResolventAPI
