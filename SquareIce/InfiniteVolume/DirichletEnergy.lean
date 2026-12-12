import SquareIce.InfiniteVolume.Dissipative

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- The Dirichlet energy of an observable, with the normalization in
`eq:S.energy` of `main.tex`. -/
def dirichletEnergy (v : D.H) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Axis,
    (‖D.translateL (step i) v - v‖ ^ 2 +
      ‖D.translateL (-step i) v - v‖ ^ 2)

lemma dirichletEnergy_nonneg (v : D.H) : 0 ≤ D.dirichletEnergy v := by
  unfold dirichletEnergy
  positivity

/-- Quadratic form of one symmetric two-direction coordinate Laplacian. -/
lemma re_inner_axisSymmetric (z : Lattice) (v : D.H) :
    re ⟪D.translateL z v + D.translateL (-z) v - (2 : ℂ) • v, v⟫_ℂ =
      -(1 / 2 : ℝ) * (‖D.translateL z v - v‖ ^ 2 +
        ‖D.translateL (-z) v - v‖ ^ 2) := by
  have hp := norm_sub_sq (𝕜 := ℂ) (D.translateL z v) v
  have hm := norm_sub_sq (𝕜 := ℂ) (D.translateL (-z) v) v
  rw [D.norm_translateL z v] at hp
  rw [D.norm_translateL (-z) v] at hm
  simp only [inner_sub_left, inner_add_left, inner_smul_left, map_sub, map_add,
    Complex.conj_ofNat]
  have htwo : re ((2 : ℂ) * ⟪v, v⟫_ℂ) = 2 * ‖v‖ ^ 2 := by
    calc
      re ((2 : ℂ) * ⟪v, v⟫_ℂ) = 2 * re ⟪v, v⟫_ℂ := by
        norm_num [RCLike.mul_re]
      _ = 2 * ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq]
  rw [htwo]
  linarith

/-- `eq:S.energy`: the actual explicit nearest-neighbor symmetric generator
has the nearest-neighbor difference-square Dirichlet form. -/
lemma re_inner_explicitSymmetric (v : D.H) :
    re ⟪D.explicitSymmetric v, v⟫_ℂ = -D.dirichletEnergy v := by
  unfold explicitSymmetric dirichletEnergy
  rw [Fin.sum_univ_two]
  simp only [smul_apply, add_apply, inner_smul_left, inner_add_left]
  norm_num [Complex.mul_re, Complex.add_re]
  have h0 := D.re_inner_axisSymmetric (step 0) v
  have h1 := D.re_inner_axisSymmetric (step 1) v
  simp [step] at h0 h1
  rw [h0, h1]
  ring

/-- `eq:S.energy` for the symmetric part of the actual generator. -/
lemma re_inner_symmetricPart (v : D.H) :
    re ⟪D.symmetricPart v, v⟫_ℂ = -D.dirichletEnergy v := by
  rw [D.symmetricPart_eq_explicit v, D.re_inner_explicitSymmetric]

/-- The symmetric part of the actual full-plane generator is dissipative. -/
lemma nonpositive_symmetricPart (v : D.H) :
    re ⟪D.symmetricPart v, v⟫_ℂ ≤ 0 := by
  rw [D.re_inner_symmetricPart]
  exact neg_nonpos.mpr (D.dirichletEnergy_nonneg v)

/-- The actual full-plane generator and its symmetric/skew decomposition form
a dissipative-skew pair, so the proved coercive resolvent theory applies to
`D.G` itself. -/
noncomputable def dissipativeSkewPair : Analysis.DissipativeSkewPair D.H where
  S := D.symmetricPart
  A := D.skewPart
  selfAdjoint_S := D.isSelfAdjoint_symmetricPart
  nonpositive_S := D.nonpositive_symmetricPart
  skewAdjoint_A := D.skewAdjoint_skewPart

@[simp] lemma dissipativeSkewPair_generator :
    D.dissipativeSkewPair.generator = D.G := by
  exact D.symmetricPart_add_skewPart

lemma re_inner_skewPart (v : D.H) : re ⟪D.skewPart v, v⟫_ℂ = 0 := by
  exact D.dissipativeSkewPair.re_inner_A_self v

/-- The symmetric/skew decomposition makes the Dirichlet form of the actual
full generator identical to that of its symmetric part. -/
lemma re_inner_G (v : D.H) :
    re ⟪D.G v, v⟫_ℂ = -D.dirichletEnergy v := by
  rw [← D.symmetricPart_add_skewPart]
  simp only [add_apply, inner_add_left, map_add, D.re_inner_skewPart, add_zero]
  rw [D.symmetricPart_eq_explicit v, D.re_inner_explicitSymmetric]

lemma nonpositive_G (v : D.H) : re ⟪D.G v, v⟫_ℂ ≤ 0 := by
  rw [D.re_inner_G]
  exact neg_nonpos.mpr (D.dirichletEnergy_nonneg v)

/-- For every positive real mass, `lambda I - G` is bijective on the genuine
full-plane `L²` Hilbert space. -/
lemma lambda_sub_G_bijective {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Bijective ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G) := by
  have h := D.dissipativeSkewPair.minus_bijective hlambda
  rwa [D.dissipativeSkewPair.minus_eq_lambda_sub_generator lambda,
    D.dissipativeSkewPair_generator] at h

/-- The bounded continuous inverse of `lambda I - D.G`, constructed from the
coercive real form of the actual generator. -/
noncomputable def resolventEquiv {lambda : ℝ} (hlambda : 0 < lambda) :
    D.H ≃L[ℂ] D.H :=
  (D.dissipativeSkewPair.minusEquiv hlambda).symm

lemma resolventEquiv_spec {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
      (D.resolventEquiv hlambda f) = f := by
  have h := D.dissipativeSkewPair.minus_apply_inverse hlambda f
  rw [D.dissipativeSkewPair.minus_eq_lambda_sub_generator lambda,
    D.dissipativeSkewPair_generator] at h
  exact h

/-- For positive mass the coercive resolvent inverts `λ I - G`. -/
theorem isUnit_lambda_sub_G {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact D.lambda_sub_G_bijective hlambda

/-- The inverse in the algebra of bounded operators acts by the coercive resolvent. -/
theorem ringInverse_lambda_sub_G_apply {lambda : ℝ} (hlambda : 0 < lambda)
    (f : D.H) :
    Ring.inverse (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G) f =
      D.resolventEquiv hlambda f := by
  let M : D.H →L[ℂ] D.H := algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G
  apply (D.lambda_sub_G_bijective hlambda).1
  change (M * Ring.inverse M) f = M (D.resolventEquiv hlambda f)
  rw [Ring.mul_inverse_cancel M (D.isUnit_lambda_sub_G hlambda)]
  exact (D.resolventEquiv_spec hlambda f).symm

/-- Green–Kubo identity in terms of the coercive resolvent at positive mass. -/
theorem greenKubo_stationary_fullPlane_coercive (lambda : ℝ)
    (hlambda : 0 < lambda) :
    (lambda : ℂ) ^ 2 * ∑ i : Axis, (-deriv (deriv fun t =>
      FiniteGreenKubo.multiCharacteristic
        (FiniteGreenKubo.operatorExpectation D.expectation D.one)
        (lambda : ℂ) D.G D.B D.C (Function.update 0 i t)) 0) =
      2 + 2 * ∑ i : Axis, D.correlation (D.phi i)
        (D.resolventEquiv hlambda (D.phi i)) := by
  have h := D.greenKubo_stationary_fullPlane lambda hlambda
    (D.isUnit_lambda_sub_G hlambda)
  simpa only [D.ringInverse_lambda_sub_G_apply hlambda] using h

/-- `eq:resolvent.energy` for any solution of the actual resolvent equation.
The right-hand side is the mass term plus the explicit nearest-neighbor
Dirichlet energy; no invertibility hypothesis is needed. -/
lemma re_inner_resolvent_equation {lambda : ℝ} {u f : D.H}
    (h : (lambda : ℂ) • u - D.G u = f) :
    re ⟪f, u⟫_ℂ = lambda * ‖u‖ ^ 2 + D.dirichletEnergy u := by
  have hreal : re ⟪(lambda : ℂ) • u, u⟫_ℂ = lambda * ‖u‖ ^ 2 := by
    calc
      re ⟪(lambda : ℂ) • u, u⟫_ℂ =
          re ((starRingEnd ℂ) (lambda : ℂ) * ⟪u, u⟫_ℂ) := by
        rw [inner_smul_left]
      _ = lambda * re ⟪u, u⟫_ℂ := by simp
      _ = lambda * ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq]
  rw [← h, inner_sub_left, map_sub, hreal, D.re_inner_G]
  ring

/-- The exact energy of the bounded resolvent solution. -/
lemma re_inner_resolventEquiv {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    re ⟪f, D.resolventEquiv hlambda f⟫_ℂ =
      lambda * ‖D.resolventEquiv hlambda f‖ ^ 2 +
        D.dirichletEnergy (D.resolventEquiv hlambda f) := by
  apply D.re_inner_resolvent_equation
  have h := D.resolventEquiv_spec hlambda f
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] using h

/-- The genuine full-plane resolvent has the standard dissipative
`lambda⁻¹` norm bound. -/
lemma resolventEquiv_norm_le {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    ‖D.resolventEquiv hlambda f‖ ≤ lambda⁻¹ * ‖f‖ := by
  let u : D.H := D.resolventEquiv hlambda f
  change ‖u‖ ≤ lambda⁻¹ * ‖f‖
  have henergy : re ⟪f, u⟫_ℂ =
      lambda * ‖u‖ ^ 2 + D.dirichletEnergy u := by
    dsimp [u]
    exact D.re_inner_resolventEquiv hlambda f
  have hquad : lambda * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ :=
    calc
      lambda * ‖u‖ ^ 2 ≤ re ⟪f, u⟫_ℂ := by
        rw [henergy]
        exact le_add_of_nonneg_right (D.dirichletEnergy_nonneg u)
      _ ≤ ‖f‖ * ‖u‖ := re_inner_le_norm f u
  have hmass : lambda * ‖u‖ ≤ ‖f‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      refine le_of_mul_le_mul_right ?_ hupos
      calc
        (lambda * ‖u‖) * ‖u‖ = lambda * ‖u‖ ^ 2 := by ring
        _ ≤ ‖f‖ * ‖u‖ := hquad
  calc
    ‖u‖ = lambda⁻¹ * (lambda * ‖u‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlambda), one_mul]
    _ ≤ lambda⁻¹ * ‖f‖ :=
      mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hlambda.le)

/-- The resolvent's nearest-neighbor Dirichlet energy is bounded by the
input norm, with the same explicit mass dependence. -/
lemma dirichletEnergy_resolventEquiv_le {lambda : ℝ}
    (hlambda : 0 < lambda) (f : D.H) :
    D.dirichletEnergy (D.resolventEquiv hlambda f) ≤ lambda⁻¹ * ‖f‖ ^ 2 := by
  let u : D.H := D.resolventEquiv hlambda f
  change D.dirichletEnergy u ≤ lambda⁻¹ * ‖f‖ ^ 2
  have henergy : re ⟪f, u⟫_ℂ =
      lambda * ‖u‖ ^ 2 + D.dirichletEnergy u := by
    dsimp [u]
    exact D.re_inner_resolventEquiv hlambda f
  have hfirst : D.dirichletEnergy u ≤ ‖f‖ * ‖u‖ :=
    calc
      D.dirichletEnergy u ≤ lambda * ‖u‖ ^ 2 + D.dirichletEnergy u :=
        le_add_of_nonneg_left (mul_nonneg hlambda.le (sq_nonneg ‖u‖))
      _ = re ⟪f, u⟫_ℂ := henergy.symm
      _ ≤ ‖f‖ * ‖u‖ := re_inner_le_norm f u
  calc
    D.dirichletEnergy u ≤ ‖f‖ * ‖u‖ := hfirst
    _ ≤ ‖f‖ * (lambda⁻¹ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (D.resolventEquiv_norm_le hlambda f) (norm_nonneg f)
    _ = lambda⁻¹ * ‖f‖ ^ 2 := by ring

end
end SquareIce.InfiniteVolume.StationaryModel
