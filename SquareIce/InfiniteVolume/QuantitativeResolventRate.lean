/-
New project corollary of the Apache-2.0 MarkovProcess-derived contractive
resolvent API (`ContractiveResolvent.lean`, commit
666cda029098a1106914fc9fa7abd1727573284a) together with the project's actual
bounded full-plane generator `StationaryModel.G`.

Nothing here is claimed as an upstream statement.  The point of this module is
that, unlike the abstract contractive-resolvent setting where the generator may
be unbounded, the square-ice generator `D.G` is a *bounded* continuous linear map
on the full-plane `L²` space `D.H`.  Consequently the two-sided resolvent
identity gives the operator identity `alpha R_alpha = 1 + R_alpha G`, hence an
*operator-norm* rate `||alpha R_alpha - 1|| <= ||G|| / alpha`, not merely strong
convergence.  Taking the quadratic form reproduces the large-mass response limit
together with an explicit two-sided `O(1/alpha)` error bound.  Both sides of
that bound are homogeneous of degree two in the observable, so the estimate is
uniform over the unit ball of `D.H`: it involves no boundedness, mean-zero or
smoothness assumption on `V`.
-/
import SquareIce.InfiniteVolume.StationaryModelResponseAsymptotic

open Filter Topology
open SquareIce.Analysis.ContractiveResolventAPI
open scoped BigOperators InnerProduct ComplexConjugate
open RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- The generator applied to a vector, written through the resolvent equation. -/
lemma G_eq_smul_sub_resolvent_equation (α : PositiveShift) (V : D.H) :
    D.G V = (α : ℂ) • V -
      ((α : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) V := by
  rw [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  abel

/-- Unit-free form of the resolvent equation: `α R_α V = V + R_α (G V)`. -/
lemma scaledResolvent_apply_eq_add_resolvent_G (α : PositiveShift) (V : D.H) :
    (α : ℂ) • D.resolventOperator α V = V + D.resolventOperator α (D.G V) := by
  have h_eq : ((α : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) V =
      (α : ℂ) • V - D.G V := by
    rw [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  have h_inv : D.resolventOperator α
      (((α : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) V) = V :=
    D.resolventEquiv_lambda_sub_G α.property V
  rw [h_eq, map_sub, map_smul] at h_inv
  exact sub_eq_iff_eq_add.mp h_inv

/-- The normalized resolvent as a bounded operator: `α R_α = 1 + R_α G`. -/
theorem scaledResolvent_eq_id_add_comp_G (α : PositiveShift) :
    (α : ℂ) • D.resolventOperator α =
      ContinuousLinearMap.id ℂ D.H + (D.resolventOperator α).comp D.G := by
  apply ContinuousLinearMap.ext
  intro V
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  exact D.scaledResolvent_apply_eq_add_resolvent_G α V

/-- Operator-norm form of the rate: `||α R_α - 1|| <= ||G|| / α`. -/
theorem opNorm_scaledResolvent_sub_id_le (α : PositiveShift) :
    ‖(α : ℂ) • D.resolventOperator α - ContinuousLinearMap.id ℂ D.H‖ ≤
      ‖D.G‖ * (α : ℝ)⁻¹ := by
  have hid : (α : ℂ) • D.resolventOperator α - ContinuousLinearMap.id ℂ D.H =
      (D.resolventOperator α).comp D.G := by
    rw [D.scaledResolvent_eq_id_add_comp_G α]
    abel
  rw [hid]
  calc
    ‖(D.resolventOperator α).comp D.G‖ ≤
        ‖D.resolventOperator α‖ * ‖D.G‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (α : ℝ)⁻¹ * ‖D.G‖ :=
      mul_le_mul_of_nonneg_right (D.opNorm_resolventOperator_le α) (norm_nonneg _)
    _ = ‖D.G‖ * (α : ℝ)⁻¹ := mul_comm _ _

/-- Quantitative strong normalization of the actual resolvent, with an explicit
`||G|| / α` rate. -/
theorem norm_scaledResolvent_sub_apply_le (α : PositiveShift) (V : D.H) :
    ‖(α : ℂ) • D.resolventOperator α V - V‖ ≤
      ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ := by
  have hsplit : (α : ℂ) • D.resolventOperator α V - V =
      ((α : ℂ) • D.resolventOperator α - ContinuousLinearMap.id ℂ D.H) V := by
    rw [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  rw [hsplit]
  calc
    ‖((α : ℂ) • D.resolventOperator α - ContinuousLinearMap.id ℂ D.H) V‖ ≤
        ‖(α : ℂ) • D.resolventOperator α - ContinuousLinearMap.id ℂ D.H‖ * ‖V‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖D.G‖ * (α : ℝ)⁻¹) * ‖V‖ :=
      mul_le_mul_of_nonneg_right (D.opNorm_scaledResolvent_sub_id_le α) (norm_nonneg _)
    _ = ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ := by ring

/-- **Two-sided quantitative large-mass asymptotic of the massive response.**
For every observable `V` in the full-plane `L²` space, the mass-scaled response
differs from `2 ||V||^2` by at most `2 ||G|| ||V||^2 / α`.  The estimate is
homogeneous of degree two in `V`, hence uniform on the unit ball. -/
theorem abs_two_norm_sq_sub_mass_mul_massiveResponse_le
    (α : PositiveShift) (V : D.H) :
    |2 * ‖V‖ ^ 2 - (α : ℝ) * D.massiveResponse α.property V| ≤
      2 * ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ ^ 2 := by
  have hkey : 2 * ‖V‖ ^ 2 -
      (α : ℝ) * D.massiveResponse α.property V =
        2 * re (inner ℂ V (V - (α : ℂ) • D.resolventOperator α V)) := by
    rw [D.mass_mul_massiveResponse α V, inner_sub_right, map_sub,
      inner_self_eq_norm_sq]
    ring
  rw [hkey]
  have hsplit : V - (α : ℂ) • D.resolventOperator α V =
      -((α : ℂ) • D.resolventOperator α V - V) := by abel
  have hbound : ‖V - (α : ℂ) • D.resolventOperator α V‖ ≤
      ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ := by
    rw [hsplit, norm_neg]
    exact D.norm_scaledResolvent_sub_apply_le α V
  calc
    |2 * re (inner ℂ V (V - (α : ℂ) • D.resolventOperator α V))| =
        2 * |re (inner ℂ V (V - (α : ℂ) • D.resolventOperator α V))| := by
      rw [abs_mul]
      norm_num
    _ ≤ 2 * (‖V‖ * ‖V - (α : ℂ) • D.resolventOperator α V‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ 2 * (‖V‖ * (‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = 2 * ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ ^ 2 := by ring

/-- The qualitative large-mass limit, re-derived from the quantitative bound
(independently of the dense-range route). -/
theorem tendsto_mass_mul_massiveResponse_of_rate (V : D.H) :
    Tendsto (fun α : PositiveShift => (α : ℝ) * D.massiveResponse α.property V)
      atTop (nhds (2 * ‖V‖ ^ 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hbound : ∀ α : PositiveShift,
      dist ((α : ℝ) * D.massiveResponse α.property V) (2 * ‖V‖ ^ 2) ≤
        2 * ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ ^ 2 := by
    intro α
    rw [Real.dist_eq, abs_sub_comm]
    exact D.abs_two_norm_sq_sub_mass_mul_massiveResponse_le α V
  refine squeeze_zero (fun α => dist_nonneg) hbound ?_
  have h0 : Tendsto (fun α : PositiveShift => ‖D.G‖ * (α : ℝ)⁻¹ * ‖V‖ ^ 2)
      atTop (nhds 0) := by
    have h := tendsto_const_mul_positiveShift_inv_atTop_zero (‖D.G‖ * ‖V‖ ^ 2)
    simpa only [mul_right_comm, mul_zero] using h
  have h2 := h0.const_mul 2
  simpa only [mul_assoc, mul_zero] using h2

/-- Uniform-in-family form of the quantitative asymptotic, matching the trace
sum appearing in `greenKubo_re_eq_massiveResponse_trace`. -/
theorem abs_trace_sub_mass_mul_massiveResponseTrace_le
    (α : PositiveShift) {ι : Type*} (s : Finset ι) (V : ι → D.H) :
    |2 * ∑ i ∈ s, ‖V i‖ ^ 2 -
        (α : ℝ) * ∑ i ∈ s, D.massiveResponse α.property (V i)| ≤
      2 * ‖D.G‖ * (α : ℝ)⁻¹ * ∑ i ∈ s, ‖V i‖ ^ 2 := by
  have hsplit : 2 * ∑ i ∈ s, ‖V i‖ ^ 2 -
      (α : ℝ) * ∑ i ∈ s, D.massiveResponse α.property (V i) =
        ∑ i ∈ s, (2 * ‖V i‖ ^ 2 -
          (α : ℝ) * D.massiveResponse α.property (V i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  calc
    |∑ i ∈ s, (2 * ‖V i‖ ^ 2 -
        (α : ℝ) * D.massiveResponse α.property (V i))| ≤
        ∑ i ∈ s, |2 * ‖V i‖ ^ 2 -
          (α : ℝ) * D.massiveResponse α.property (V i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, 2 * ‖D.G‖ * (α : ℝ)⁻¹ * ‖V i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        D.abs_two_norm_sq_sub_mass_mul_massiveResponse_le α (V i)
    _ = 2 * ‖D.G‖ * (α : ℝ)⁻¹ * ∑ i ∈ s, ‖V i‖ ^ 2 := by
      rw [Finset.mul_sum]

/-- Large-mass asymptotics of the Green--Kubo trace identity: the response
trace is `2 ∑ ||phi_i||^2 / α` up to an explicit `O(1/α^2)` error. -/
theorem greenKubo_trace_mass_rate (α : PositiveShift) :
    |re (((α : ℝ) : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
        FiniteGreenKubo.multiCharacteristic
          (FiniteGreenKubo.operatorExpectation D.expectation D.one)
          ((α : ℝ) : ℂ) D.G D.B D.C (Function.update 0 i t)) 0)) -
        (2 + 2 * (α : ℝ)⁻¹ * ∑ i : Axis, ‖D.phi i‖ ^ 2)| ≤
      2 * ‖D.G‖ * (α : ℝ)⁻¹ * (α : ℝ)⁻¹ * ∑ i : Axis, ‖D.phi i‖ ^ 2 := by
  rw [D.greenKubo_re_eq_massiveResponse_trace α.property]
  have h := D.abs_trace_sub_mass_mul_massiveResponseTrace_le α
    (Finset.univ : Finset Axis) D.phi
  have hα : (α : ℝ) ≠ 0 := α.property.ne'
  have hmul : (α : ℝ)⁻¹ * ((α : ℝ) * ∑ i : Axis,
      D.massiveResponse α.property (D.phi i)) =
        ∑ i : Axis, D.massiveResponse α.property (D.phi i) := by
    rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  have hid : (2 + ∑ i : Axis, D.massiveResponse α.property (D.phi i)) -
      (2 + 2 * (α : ℝ)⁻¹ * ∑ i : Axis, ‖D.phi i‖ ^ 2) =
        -((α : ℝ)⁻¹ * (2 * ∑ i : Axis, ‖D.phi i‖ ^ 2 -
          (α : ℝ) * ∑ i : Axis, D.massiveResponse α.property (D.phi i))) := by
    rw [mul_sub, hmul]
    ring
  rw [hid, abs_neg, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr α.property.le)]
  calc
    (α : ℝ)⁻¹ * |2 * ∑ i : Axis, ‖D.phi i‖ ^ 2 -
        (α : ℝ) * ∑ i : Axis, D.massiveResponse α.property (D.phi i)| ≤
        (α : ℝ)⁻¹ * (2 * ‖D.G‖ * (α : ℝ)⁻¹ *
          ∑ i : Axis, ‖D.phi i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr α.property.le)
    _ = 2 * ‖D.G‖ * (α : ℝ)⁻¹ * (α : ℝ)⁻¹ * ∑ i : Axis, ‖D.phi i‖ ^ 2 := by
      ring

#print axioms G_eq_smul_sub_resolvent_equation
#print axioms scaledResolvent_apply_eq_add_resolvent_G
#print axioms scaledResolvent_eq_id_add_comp_G
#print axioms opNorm_scaledResolvent_sub_id_le
#print axioms norm_scaledResolvent_sub_apply_le
#print axioms abs_two_norm_sq_sub_mass_mul_massiveResponse_le
#print axioms tendsto_mass_mul_massiveResponse_of_rate
#print axioms abs_trace_sub_mass_mul_massiveResponseTrace_le
#print axioms greenKubo_trace_mass_rate

end
end SquareIce.InfiniteVolume.StationaryModel
