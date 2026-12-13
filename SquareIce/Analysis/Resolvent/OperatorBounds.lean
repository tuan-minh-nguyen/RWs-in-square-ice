/-
Quantitative extensions of the SquareIce bounded-generator Laplace resolvent API.
Original additions in this file are distributed under Apache License 2.0; see
`LICENSE` in the project root. Recycled upstream notice details are retained
in SquareIce/THIRD_PARTY_NOTICES.md.
-/
import SquareIce.Analysis.Resolvent.OperatorSemigroup

noncomputable section

open ComplexConjugate InnerProductSpace MeasureTheory NormedSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

/-- Each semigroup orbit is continuous, including at time zero. -/
theorem continuous_operatorSemigroup_apply (G : E →L[ℂ] E) (u : E) :
    Continuous (fun t : ℝ => operatorSemigroup G t u) :=
  continuous_iff_continuousAt.2 fun t => (operatorSemigroup_hasDerivAt G u t).continuousAt

omit [CompleteSpace E] in
/-- The time-zero semigroup is the identity on vectors. -/
@[simp] theorem operatorSemigroup_zero_apply (G : E →L[ℂ] E) (u : E) :
    operatorSemigroup G 0 u = u := by
  simp [operatorSemigroup]

omit [CompleteSpace E] in
/-- The vector Laplace transform obeys the elementary contraction resolvent
bound.  This is a consequence of the integral representation, not an extra
spectral assumption. -/
theorem laplaceVector_norm_le (G : E →L[ℂ] E) {lambda : ℝ}
    (hlambda : 0 < lambda) (u : E)
    (hcontract : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t‖ ≤ 1) :
    ‖laplaceVector G lambda u‖ ≤ lambda⁻¹ * ‖u‖ := by
  rw [laplaceVector]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-lambda * t) * ‖u‖)
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -lambda) (by linarith) 0).mul_const ‖u‖
  calc
    ‖∫ t in Set.Ioi 0, dampedOrbit G lambda u t‖
        ≤ ∫ t in Set.Ioi 0, Real.exp (-lambda * t) * ‖u‖ := by
          apply norm_integral_le_of_norm_le hint
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact dampedOrbit_norm_le G lambda u hcontract ht.le
    _ = lambda⁻¹ * ‖u‖ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (by linarith : -lambda < 0)]
      field_simp
      simp

/-- The inverse resolvent contracts by `lambda⁻¹` on every vector. -/
theorem resolventEquiv_symm_norm_le (G : E →L[ℂ] E) {lambda : ℝ}
    (hlambda : 0 < lambda) (u : E)
    (hcontract : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t‖ ≤ 1) :
    ‖(resolventEquiv G hlambda hcontract).symm u‖ ≤ lambda⁻¹ * ‖u‖ := by
  rw [resolventEquiv_symm_apply G hlambda u hcontract]
  exact laplaceVector_norm_le G hlambda u hcontract

/-- The operator-norm resolvent estimate `‖(lambda I - G)⁻¹‖ ≤ lambda⁻¹`. -/
theorem resolventEquiv_symm_opNorm_le (G : E →L[ℂ] E) {lambda : ℝ}
    (hlambda : 0 < lambda)
    (hcontract : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup G t‖ ≤ 1) :
    ‖(resolventEquiv G hlambda hcontract).symm.toContinuousLinearMap‖ ≤ lambda⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlambda.le)
  intro u
  exact resolventEquiv_symm_norm_le G hlambda u hcontract

/-- A bounded generator equipped with the contraction estimate needed by the
Laplace-resolvent construction.  Only nonnegative times are required.

This structure packages an analytic hypothesis.  Constructing a value still
requires a model-specific proof that the exponential semigroup contracts. -/
structure BoundedContractionGenerator (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  generator : E →L[ℂ] E
  semigroup_contractive : ∀ t : ℝ, 0 ≤ t → ‖operatorSemigroup generator t‖ ≤ 1

namespace BoundedContractionGenerator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
variable (𝒢 : BoundedContractionGenerator E)

/-- The semigroup of a bundled contraction generator. -/
abbrev semigroup (t : ℝ) : E →L[ℂ] E := operatorSemigroup 𝒢.generator t

/-- The operator `lambda I - 𝒢.generator`. -/
def resolvent (lambda : ℝ) : E →L[ℂ] E := resolventOperator 𝒢.generator lambda

/-- The bounded inverse of `resolvent`, as a continuous linear map. -/
def inverse {lambda : ℝ} (hlambda : 0 < lambda) : E →L[ℂ] E :=
  (resolventEquiv 𝒢.generator hlambda 𝒢.semigroup_contractive).symm.toContinuousLinearMap

/-- The bundled inverse is exactly the vector Laplace transform. -/
@[simp] theorem inverse_apply {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    𝒢.inverse hlambda u = laplaceVector 𝒢.generator lambda u := by
  exact resolventEquiv_symm_apply 𝒢.generator hlambda u 𝒢.semigroup_contractive

/-- Right-inverse identity for the bundled resolvent API. -/
theorem resolvent_inverse {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    𝒢.resolvent lambda (𝒢.inverse hlambda u) = u := by
  rw [inverse_apply]
  exact resolventOperator_laplaceVector 𝒢.generator hlambda u 𝒢.semigroup_contractive

/-- Left-inverse identity for the bundled resolvent API. -/
theorem inverse_resolvent {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    𝒢.inverse hlambda (𝒢.resolvent lambda u) = u := by
  rw [inverse_apply]
  exact laplaceVector_resolventOperator 𝒢.generator hlambda u 𝒢.semigroup_contractive

/-- The inverse resolvent is one-to-one in positive mass. -/
theorem inverse_injective {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Injective (𝒢.inverse hlambda) := by
  intro u v huv
  simpa only [resolvent_inverse] using congrArg (𝒢.resolvent lambda) huv

omit [CompleteSpace E] in
/-- The difference of the resolvent operators at two masses. -/
theorem resolvent_sub (lambda mu : ℝ) (u : E) :
    𝒢.resolvent lambda u - 𝒢.resolvent mu u = (lambda - mu) • u := by
  simp only [resolvent, SquareIce.Analysis.resolventOperator, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply]
  module

/-- Pointwise form of the classical resolvent identity. -/
theorem inverse_sub_inverse {lambda mu : ℝ} (hlambda : 0 < lambda)
    (hmu : 0 < mu) (u : E) :
    𝒢.inverse hlambda u - 𝒢.inverse hmu u =
      (mu - lambda) • 𝒢.inverse hlambda (𝒢.inverse hmu u) := by
  have hinj : Function.Injective (𝒢.resolvent lambda) :=
    resolventOperator_injective 𝒢.generator hlambda 𝒢.semigroup_contractive
  apply hinj
  simp only [map_sub, ContinuousLinearMap.map_smul_of_tower, resolvent_inverse]
  have h := resolvent_sub 𝒢 lambda mu (𝒢.inverse hmu u)
  rw [resolvent_inverse] at h
  rw [eq_add_of_sub_eq h]
  module

/-- The classical resolvent identity for the bundled inverses. -/
theorem inverse_resolvent_identity {lambda mu : ℝ} (hlambda : 0 < lambda)
    (hmu : 0 < mu) :
    𝒢.inverse hlambda - 𝒢.inverse hmu =
      (mu - lambda) • (𝒢.inverse hlambda).comp (𝒢.inverse hmu) := by
  ext u
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  exact inverse_sub_inverse 𝒢 hlambda hmu u

/-- The quantitative inverse-resolvent bound for the bundled API. -/
theorem inverse_norm_le {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    ‖𝒢.inverse hlambda u‖ ≤ lambda⁻¹ * ‖u‖ := by
  rw [inverse_apply]
  exact laplaceVector_norm_le 𝒢.generator hlambda u 𝒢.semigroup_contractive

/-- Operator-norm form of the quantitative inverse-resolvent bound. -/
theorem inverse_opNorm_le {lambda : ℝ} (hlambda : 0 < lambda) :
    ‖𝒢.inverse hlambda‖ ≤ lambda⁻¹ := by
  exact resolventEquiv_symm_opNorm_le 𝒢.generator hlambda 𝒢.semigroup_contractive

/-- Green--Kubo scalar identity in the bundled API. -/
theorem integral_correlation_eq {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (∫ t in Set.Ioi 0, semigroupCorrelation 𝒢.generator lambda u t) =
      ⟪u, 𝒢.inverse hlambda u⟫_ℂ := by
  rw [inverse_apply]
  simpa only [resolventEquiv_symm_apply] using
    integral_inner_operatorSemigroup_eq_resolvent 𝒢.generator hlambda u
      𝒢.semigroup_contractive

end BoundedContractionGenerator

end SquareIce.Analysis
