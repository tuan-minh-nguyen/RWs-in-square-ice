import SquareIce.InfiniteVolume.GreenKubo
import SquareIce.InfiniteVolume.DirichletEnergy
import SquareIce.Analysis.MassiveResponseComparison

/-!
# Actual massive response of the full-plane generator

Specializes the bounded dissipative/skew response theory to `StationaryModel.G`.
The `IsUnit` premise in `GreenKubo.lean` is proved rather than assumed.  The
response uses the genuine nearest-neighbour Dirichlet energy of `eq:S.energy`.
No stationary probability law is constructed: `D : StationaryModel` remains an
explicit dependency.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- The coercive resolvent makes `λ - G` a unit in the bounded-operator algebra. -/
private theorem isUnit_lambda_sub_G_aux {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact D.lambda_sub_G_bijective hlambda

/-- The algebraic ring inverse is exactly the constructed coercive resolvent. -/
private theorem ringInverse_lambda_sub_G_aux {lambda : ℝ} (hlambda : 0 < lambda) :
    Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) =
      (D.resolventEquiv hlambda).toContinuousLinearMap := by
  let T : D.H →L[ℂ] D.H :=
    algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G
  let R : D.H →L[ℂ] D.H := (D.resolventEquiv hlambda).toContinuousLinearMap
  have hT : IsUnit T := D.isUnit_lambda_sub_G_aux hlambda
  have hTR : T * R = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    change ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
      (D.resolventEquiv hlambda f) = f
    exact D.resolventEquiv_spec hlambda f
  change Ring.inverse T = R
  rw [← mul_one (Ring.inverse T)]
  exact (Ring.inverse_mul_eq_iff_eq_mul T 1 R hT).2 hTR.symm

/-- Twice the mass-plus-Dirichlet energy of the actual resolvent solution. -/
def massiveResponse {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) : ℝ :=
  2 * (lambda * ‖D.resolventEquiv hlambda V‖ ^ 2 +
    D.dirichletEnergy (D.resolventEquiv hlambda V))

/-- The massive response is twice the real resolvent quadratic form. -/
theorem massiveResponse_eq_two_re_inner {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) :
    D.massiveResponse hlambda V =
      2 * re ⟪V, D.resolventEquiv hlambda V⟫_ℂ := by
  rw [massiveResponse, D.re_inner_resolventEquiv]

/-- The response is the positive Schur response of the literal decomposition of `G`. -/
theorem massiveResponse_eq_two_schurResponse {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) :
    D.massiveResponse hlambda V =
      2 * D.dissipativeSkewPair.schurResponse hlambda V := by
  rw [massiveResponse_eq_two_re_inner,
    ← D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  rfl

/-- The primal `H`-energy of the actual generator, explicitly. -/
theorem dissipativeSkewPair_hEnergy (lambda : ℝ) (v : D.H) :
    D.dissipativeSkewPair.hEnergy lambda v =
      lambda * ‖v‖ ^ 2 + D.dirichletEnergy v := by
  rw [Analysis.DissipativeSkewPair.hEnergy,
    D.dissipativeSkewPair.re_inner_H_apply]
  change lambda * ‖v‖ ^ 2 - re ⟪D.symmetricPart v, v⟫_ℂ = _
  rw [D.re_inner_symmetricPart]
  ring

/-- Twice the Schur objective, written with the literal Dirichlet and skew
energies.  The factor two matches `massiveResponse`. -/
def massiveObjective {lambda : ℝ} (hlambda : 0 < lambda) (V f : D.H) : ℝ :=
  2 * (2 * re ⟪V, f⟫_ℂ -
    (lambda * ‖f‖ ^ 2 + D.dirichletEnergy f +
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.skewPart f)))

/-- Exact variational formula for the actual full-plane massive response. -/
theorem massiveResponse_isGreatest {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) :
    IsGreatest (Set.range (D.massiveObjective hlambda V))
      (D.massiveResponse hlambda V) := by
  have h := D.dissipativeSkewPair.schurResponse_isGreatest hlambda V
  have hobj (f : D.H) :
      D.massiveObjective hlambda V f =
        2 * D.dissipativeSkewPair.schurObjective hlambda V f := by
    rw [massiveObjective, Analysis.DissipativeSkewPair.schurObjective,
      Analysis.DissipativeSkewPair.schurEnergy,
      ← D.dissipativeSkewPair_hEnergy]
    rfl
  rw [massiveResponse_eq_two_schurResponse]
  constructor
  · obtain ⟨f, hf⟩ := h.1
    refine ⟨f, ?_⟩
    rw [hobj, hf]
  · intro y hy
    obtain ⟨f, rfl⟩ := hy
    rw [hobj]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨f, rfl⟩) (by norm_num)

/-- The actual massive response is nonnegative. -/
theorem massiveResponse_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    0 ≤ D.massiveResponse hlambda V := by
  rw [massiveResponse_eq_two_schurResponse]
  exact mul_nonneg (by norm_num)
    (D.dissipativeSkewPair.schurResponse_nonneg hlambda V)

/-- Coercive upper bound for the actual response.  This is the explicit
bounded-observable consequence of `resolventEquiv_norm_le`; no cutoff height
or finite stream moment is needed. -/
theorem massiveResponse_le_inv_mass {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) :
    D.massiveResponse hlambda V ≤ 2 * lambda⁻¹ * ‖V‖ ^ 2 := by
  rw [massiveResponse_eq_two_re_inner]
  have hinner : re ⟪V, D.resolventEquiv hlambda V⟫_ℂ ≤
      ‖V‖ * (lambda⁻¹ * ‖V‖) := by
    calc
      re ⟪V, D.resolventEquiv hlambda V⟫_ℂ ≤
          ‖V‖ * ‖D.resolventEquiv hlambda V‖ := re_inner_le_norm _ _
      _ ≤ ‖V‖ * (lambda⁻¹ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (D.resolventEquiv_norm_le hlambda V)
          (norm_nonneg V)
  calc
    2 * re ⟪V, D.resolventEquiv hlambda V⟫_ℂ ≤
        2 * (‖V‖ * (lambda⁻¹ * ‖V‖)) :=
      mul_le_mul_of_nonneg_left hinner (by norm_num)
    _ = 2 * lambda⁻¹ * ‖V‖ ^ 2 := by ring

/-- Mass interpolation for the actual massive response.  The nonreversible
response is not assumed monotone; both comparisons use the Schur energies. -/
theorem massiveResponse_mass_comparison {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : D.H) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    D.massiveResponse hmu V ≤ rho⁻¹ * D.massiveResponse hlambda V ∧
      D.massiveResponse hlambda V ≤ rho⁻¹ * D.massiveResponse hmu V := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have h := D.dissipativeSkewPair.resolventQuadratic_mass_comparison
    hlambda hrho hrho1 hmass_lower hmass_upper V
  dsimp only at h ⊢
  simp only [D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse] at h
  simp only [massiveResponse_eq_two_schurResponse]
  constructor
  · calc
      2 * D.dissipativeSkewPair.schurResponse hmu V ≤
          2 * (rho⁻¹ * D.dissipativeSkewPair.schurResponse hlambda V) :=
        mul_le_mul_of_nonneg_left h.1 (show (0 : ℝ) ≤ 2 by norm_num)
      _ = rho⁻¹ * (2 * D.dissipativeSkewPair.schurResponse hlambda V) := by ring
  · calc
      2 * D.dissipativeSkewPair.schurResponse hlambda V ≤
          2 * (rho⁻¹ * D.dissipativeSkewPair.schurResponse hmu V) :=
        mul_le_mul_of_nonneg_left h.2 (show (0 : ℝ) ≤ 2 by norm_num)
      _ = rho⁻¹ * (2 * D.dissipativeSkewPair.schurResponse hmu V) := by ring

/-- Green--Kubo with `IsUnit` discharged and the ring inverse identified. -/
private theorem greenKubo_actual_resolvent_aux {lambda : ℝ} (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i : Axis, D.correlation (D.phi i)
        (D.resolventEquiv hlambda (D.phi i)) := by
  have h := D.greenKubo_stationary_fullPlane lambda hlambda
    (D.isUnit_lambda_sub_G_aux hlambda)
  rw [D.ringInverse_lambda_sub_G_aux hlambda] at h
  exact h

/-- Real trace form of the Green--Kubo/massive-response bridge. -/
theorem greenKubo_re_eq_massiveResponse_trace {lambda : ℝ}
    (hlambda : 0 < lambda) :
    re ((lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0)) =
      2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i) := by
  rw [D.greenKubo_actual_resolvent_aux hlambda]
  simp only [map_add, RCLike.ofNat_re, RCLike.ofNat_mul_re, map_sum]
  rw [Finset.mul_sum]
  apply congrArg (2 + ·)
  apply Finset.sum_congr rfl
  intro i hi
  rw [massiveResponse_eq_two_re_inner]
  congr 1
  exact congrArg re (D.inner_phi_eq_correlation i _).symm

#print axioms massiveResponse_eq_two_re_inner
#print axioms dissipativeSkewPair_hEnergy
#print axioms massiveResponse_eq_two_schurResponse
#print axioms massiveResponse_isGreatest
#print axioms massiveResponse_nonneg
#print axioms massiveResponse_le_inv_mass
#print axioms massiveResponse_mass_comparison
#print axioms greenKubo_re_eq_massiveResponse_trace

end
end SquareIce.InfiniteVolume.StationaryModel
