/-
Deterministic Schur-form and comparison lemmas for the massive response.

This file proves the operator algebra used after `celmass2` in the source.
It does not assume any cell estimate, multiplier estimate, or target bound.
-/
import SquareIce.Analysis.Resolvent.DissipativeSkewOperator

noncomputable section

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- The dual energy is the primal energy of the inverse image. -/
theorem hMinusEnergy_eq_hEnergy_inverse {lambda : ℝ} (hlambda : 0 < lambda)
    (u : E) :
    P.hMinusEnergy hlambda u =
      P.hEnergy lambda ((P.hEquiv hlambda).symm u) := by
  rw [hMinusEnergy, hEnergy]
  nth_rewrite 1 [← P.H_apply_inverse hlambda u]
  rfl

/-- The dual energy is nonnegative. -/
theorem hMinusEnergy_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    0 ≤ P.hMinusEnergy hlambda u := by
  rw [P.hMinusEnergy_eq_hEnergy_inverse]
  exact P.hEnergy_nonneg hlambda.le _

/-- Real symmetry of the inverse `H`-form. -/
theorem re_inner_hInverse_symm {lambda : ℝ} (hlambda : 0 < lambda) (u v : E) :
    re ⟪u, (P.hEquiv hlambda).symm v⟫_ℂ =
      re ⟪(P.hEquiv hlambda).symm u, v⟫_ℂ := by
  let x := (P.hEquiv hlambda).symm u
  let y := (P.hEquiv hlambda).symm v
  have hx : P.H lambda x = u := P.H_apply_inverse hlambda u
  have hy : P.H lambda y = v := P.H_apply_inverse hlambda v
  change re ⟪u, y⟫_ℂ = re ⟪x, v⟫_ℂ
  rw [← hx, ← hy]
  exact P.re_inner_H_symm lambda x y

/-- The positive Schur-form operator `H - A H⁻¹ A`.  Since `A† = -A`,
this is `H + A† H⁻¹ A`, the operator appearing in `prop:massive.resp`. -/
def schurOperator {lambda : ℝ} (hlambda : 0 < lambda) : E →L[ℂ] E :=
  P.H lambda - P.A.comp ((P.hEquiv hlambda).symm.toContinuousLinearMap.comp P.A)

@[simp] theorem schurOperator_apply {lambda : ℝ} (hlambda : 0 < lambda) (f : E) :
    P.schurOperator hlambda f =
      P.H lambda f - P.A ((P.hEquiv hlambda).symm (P.A f)) := by
  rfl

/-- The quadratic form of `schurOperator`, written without adjoints. -/
def schurEnergy {lambda : ℝ} (hlambda : 0 < lambda) (f : E) : ℝ :=
  P.hEnergy lambda f + P.hMinusEnergy hlambda (P.A f)

theorem re_inner_schurOperator_self {lambda : ℝ} (hlambda : 0 < lambda) (f : E) :
    re ⟪P.schurOperator hlambda f, f⟫_ℂ = P.schurEnergy hlambda f := by
  let y := (P.hEquiv hlambda).symm (P.A f)
  have hA := congrArg re (P.A.adjoint_inner_left f y)
  rw [P.skewAdjoint_A] at hA
  simp only [neg_apply, inner_neg_left, map_neg] at hA
  rw [schurOperator_apply, inner_sub_left, map_sub, schurEnergy, hMinusEnergy]
  change re ⟪P.H lambda f, f⟫_ℂ - re ⟪P.A y, f⟫_ℂ =
    re ⟪P.H lambda f, f⟫_ℂ + re ⟪P.A f, y⟫_ℂ
  rw [inner_re_symm y (P.A f)] at hA
  linarith

/-- Real self-adjointness of the Schur form. -/
theorem re_inner_schurOperator_symm {lambda : ℝ} (hlambda : 0 < lambda) (f g : E) :
    re ⟪P.schurOperator hlambda f, g⟫_ℂ =
      re ⟪f, P.schurOperator hlambda g⟫_ℂ := by
  let y := (P.hEquiv hlambda).symm (P.A f)
  let z := (P.hEquiv hlambda).symm (P.A g)
  have hleft := congrArg re (P.A.adjoint_inner_left g y)
  have hright := congrArg re (P.A.adjoint_inner_right f z)
  rw [P.skewAdjoint_A] at hleft hright
  simp only [neg_apply, inner_neg_left, inner_neg_right, map_neg] at hleft hright
  simp only [schurOperator_apply, inner_sub_left, inner_sub_right, map_sub]
  change re ⟪P.H lambda f, g⟫_ℂ - re ⟪P.A y, g⟫_ℂ =
    re ⟪f, P.H lambda g⟫_ℂ - re ⟪f, P.A z⟫_ℂ
  rw [P.re_inner_H_symm]
  have hInv : re ⟪y, P.A g⟫_ℂ = re ⟪P.A f, z⟫_ℂ := by
    exact (P.re_inner_hInverse_symm hlambda (P.A f) (P.A g)).symm
  linarith

/-- Coercivity of the Schur form, with the same mass constant as `H`. -/
theorem realForm_schur_coercive {lambda : ℝ} (hlambda : 0 < lambda) :
    IsCoercive (realForm (P.schurOperator hlambda)) := by
  refine ⟨lambda, hlambda, fun f ↦ ?_⟩
  rw [realForm_apply, P.re_inner_schurOperator_self]
  have hH := P.hEnergy_lower lambda f
  have hA := P.hMinusEnergy_nonneg hlambda (P.A f)
  have hh : lambda * ‖f‖ ^ 2 ≤
      P.hEnergy lambda f + P.hMinusEnergy hlambda (P.A f) :=
    hH.trans (le_add_of_nonneg_right hA)
  simpa only [schurEnergy, hEnergy, pow_two, mul_assoc] using hh

private theorem schur_bijective {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Bijective (P.schurOperator hlambda) := by
  let e : E ≃L[ℝ] E :=
    (P.realForm_schur_coercive hlambda).continuousLinearEquivOfBilin
  have he (x : E) : e x = P.schurOperator hlambda x := by
    apply ext_inner_right ℝ
    intro y
    rw [IsCoercive.continuousLinearEquivOfBilin_apply]
    rfl
  constructor
  · intro x y hxy
    apply e.injective
    simpa only [he] using hxy
  · intro y
    obtain ⟨x, hx⟩ := e.surjective y
    exact ⟨x, by simpa only [he] using hx⟩

/-- The bounded inverse of the positive Schur-form operator. -/
def schurEquiv {lambda : ℝ} (hlambda : 0 < lambda) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofBijective (P.schurOperator hlambda)
    (LinearMap.ker_eq_bot.mpr (P.schur_bijective hlambda).1)
    (LinearMap.range_eq_top.mpr (P.schur_bijective hlambda).2)

@[simp] theorem schur_apply_inverse {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    P.schurOperator hlambda ((P.schurEquiv hlambda).symm u) = u :=
  (P.schurEquiv hlambda).apply_symm_apply u

/-- Nonnegativity of the Schur energy. -/
theorem schurEnergy_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (f : E) :
    0 ≤ P.schurEnergy hlambda f := by
  exact add_nonneg (P.hEnergy_nonneg hlambda.le f)
    (P.hMinusEnergy_nonneg hlambda (P.A f))

/-- The scalar response of the positive Schur-form operator. -/
def schurResponse {lambda : ℝ} (hlambda : 0 < lambda) (V : E) : ℝ :=
  re ⟪V, (P.schurEquiv hlambda).symm V⟫_ℂ

/-- The response is the Schur energy of its minimizing vector. -/
theorem schurResponse_eq_energy {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.schurResponse hlambda V =
      P.schurEnergy hlambda ((P.schurEquiv hlambda).symm V) := by
  rw [schurResponse]
  nth_rewrite 1 [← P.schur_apply_inverse hlambda V]
  exact P.re_inner_schurOperator_self hlambda _

theorem schurResponse_nonneg {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    0 ≤ P.schurResponse hlambda V := by
  rw [P.schurResponse_eq_energy]
  exact P.schurEnergy_nonneg hlambda _

/-- The nonreversible resolvent quadratic form is exactly the positive
Schur-form response.  This is the bounded-operator content of
`eq:massive.resp`, without a square-root construction. -/
theorem resolventQuadratic_eq_schurResponse {lambda : ℝ}
    (hlambda : 0 < lambda) (V : E) :
    P.resolventQuadratic hlambda V = P.schurResponse hlambda V := by
  let f := (P.schurEquiv hlambda).symm V
  let y := (P.hEquiv hlambda).symm (P.A f)
  have hf : P.H lambda f - P.A y = V := by
    simpa only [schurOperator_apply, f, y] using P.schur_apply_inverse hlambda V
  have hy : P.H lambda y = P.A f := P.H_apply_inverse hlambda (P.A f)
  have hx : (P.minusEquiv hlambda).symm V = f + y := by
    apply (P.minus_bijective hlambda).1
    rw [P.minus_apply_inverse]
    symm
    calc
      P.minus lambda (f + y) = P.H lambda f + P.H lambda y -
          P.A f - P.A y := by
            simp only [minus, sub_apply, map_add]
            abel
      _ = P.H lambda f - P.A y := by rw [hy]; abel
      _ = V := hf
  have hcross : re ⟪V, y⟫_ℂ = 0 := by
    rw [← hf, inner_sub_left, map_sub, P.re_inner_A_self, sub_zero,
      P.re_inner_H_symm, hy, inner_re_symm f (P.A f), P.re_inner_A_self]
  rw [resolventQuadratic, schurResponse, hx, inner_add_right, map_add, hcross,
    add_zero]

/-- Completion of the square for the Schur energy. -/
theorem schurEnergy_sub {lambda : ℝ} (hlambda : 0 < lambda) (f g : E) :
    P.schurEnergy hlambda (f - g) = P.schurEnergy hlambda f -
      2 * re ⟪P.schurOperator hlambda g, f⟫_ℂ + P.schurEnergy hlambda g := by
  have hcross : re ⟪P.schurOperator hlambda f, g⟫_ℂ =
      re ⟪P.schurOperator hlambda g, f⟫_ℂ :=
    (P.re_inner_schurOperator_symm hlambda f g).trans
      (inner_re_symm f (P.schurOperator hlambda g))
  rw [← P.re_inner_schurOperator_self, ← P.re_inner_schurOperator_self,
    ← P.re_inner_schurOperator_self]
  simp only [map_sub, inner_sub_left, inner_sub_right, map_sub]
  rw [hcross]
  ring

/-- The quadratic function maximized in the exact massive-response
variational formula. -/
def schurObjective {lambda : ℝ} (hlambda : 0 < lambda) (V f : E) : ℝ :=
  2 * re ⟪V, f⟫_ℂ - P.schurEnergy hlambda f

theorem schurObjective_eq {lambda : ℝ} (hlambda : 0 < lambda) (V f : E) :
    P.schurObjective hlambda V f = P.schurResponse hlambda V -
      P.schurEnergy hlambda (f - (P.schurEquiv hlambda).symm V) := by
  let x := (P.schurEquiv hlambda).symm V
  have hx : P.schurOperator hlambda x = V := P.schur_apply_inverse hlambda V
  have hresp : P.schurResponse hlambda V = P.schurEnergy hlambda x :=
    P.schurResponse_eq_energy hlambda V
  rw [hresp, P.schurEnergy_sub]
  change 2 * re ⟪V, f⟫_ℂ - P.schurEnergy hlambda f = _
  rw [hx]
  ring

/-- **Exact variational formula.**  The Schur response is the maximum of
`2 re ⟪V,f⟫ - ⟪f,Hf⟫ - ⟪Af,H⁻¹Af⟫`; the maximizer is `K⁻¹V`.
There is no probabilistic or finite-dimensional hypothesis. -/
theorem schurResponse_isGreatest {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    IsGreatest (Set.range (P.schurObjective hlambda V))
      (P.schurResponse hlambda V) := by
  constructor
  · refine ⟨(P.schurEquiv hlambda).symm V, ?_⟩
    rw [P.schurObjective_eq]
    simp [schurEnergy, hEnergy, hMinusEnergy]
  · intro y hy
    obtain ⟨f, rfl⟩ := hy
    rw [P.schurObjective_eq]
    exact sub_le_self _ (P.schurEnergy_nonneg hlambda _)

@[simp] theorem schurObjective_inverse {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.schurObjective hlambda V ((P.schurEquiv hlambda).symm V) =
      P.schurResponse hlambda V := by
  rw [P.schurObjective_eq]
  simp [schurEnergy, hEnergy, hMinusEnergy]

/-- Real homogeneity of the Schur energy. -/
theorem schurEnergy_real_smul {lambda : ℝ} (hlambda : 0 < lambda) (c : ℝ)
    (f : E) : P.schurEnergy hlambda ((c : ℂ) • f) =
      c ^ 2 * P.schurEnergy hlambda f := by
  rw [← P.re_inner_schurOperator_self]
  simp only [map_smul, inner_smul_left, inner_smul_right]
  rw [← P.re_inner_schurOperator_self]
  simp [pow_two]
  ring

theorem schurObjective_real_smul {lambda : ℝ} (hlambda : 0 < lambda) (c : ℝ)
    (V f : E) : P.schurObjective hlambda V ((c : ℂ) • f) =
      2 * c * re ⟪V, f⟫_ℂ - c ^ 2 * P.schurEnergy hlambda f := by
  rw [schurObjective, P.schurEnergy_real_smul, inner_smul_right]
  simp [mul_assoc]

/-- Quantitative comparison from the exact variational formula.  If
`E_a ≤ c E_b`, then the inverse responses satisfy `R_b ≤ c R_a`.
The direction of the inequality is important. -/
theorem schurResponse_le_of_energy_le {lambda mu c : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hc : 0 < c)
    (hEnergy : ∀ f : E, P.schurEnergy hlambda f ≤ c * P.schurEnergy hmu f)
    (V : E) :
    P.schurResponse hmu V ≤ c * P.schurResponse hlambda V := by
  let x := (P.schurEquiv hmu).symm V
  have hx : P.schurObjective hmu V x = P.schurResponse hmu V :=
    P.schurObjective_inverse hmu V
  have hle : P.schurObjective hlambda V (((c⁻¹ : ℝ) : ℂ) • x) ≤
      P.schurResponse hlambda V := by
    rw [P.schurObjective_eq]
    exact sub_le_self _ (P.schurEnergy_nonneg hlambda _)
  have henergy : P.schurEnergy hlambda x / c ≤ P.schurEnergy hmu x := by
    apply (div_le_iff₀ hc).2
    simpa only [mul_comm] using hEnergy x
  have hscaled := mul_le_mul_of_nonneg_left hle hc.le
  rw [P.schurObjective_real_smul] at hscaled
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [← hx]
  change 2 * re ⟪V, x⟫_ℂ - P.schurEnergy hmu x ≤ _
  calc
    2 * re ⟪V, x⟫_ℂ - P.schurEnergy hmu x ≤
        2 * re ⟪V, x⟫_ℂ - P.schurEnergy hlambda x / c := by
      linarith
    _ = c * (2 * c⁻¹ * re ⟪V, x⟫_ℂ -
        c⁻¹ ^ 2 * P.schurEnergy hlambda x) := by
      field_simp
    _ ≤ c * P.schurResponse hlambda V := hscaled

/-- Completion of the square for the `H`-energy. -/
theorem hEnergy_sub (lambda : ℝ) (f g : E) :
    P.hEnergy lambda (f - g) = P.hEnergy lambda f -
      2 * re ⟪P.H lambda g, f⟫_ℂ + P.hEnergy lambda g := by
  have hcross : re ⟪P.H lambda f, g⟫_ℂ = re ⟪P.H lambda g, f⟫_ℂ :=
    (P.re_inner_H_symm lambda f g).trans (inner_re_symm f (P.H lambda g))
  simp only [hEnergy, map_sub, inner_sub_left, inner_sub_right, map_sub]
  rw [hcross]
  ring

/-- Objective whose maximum is the dual `H`-energy. -/
def hDualObjective (lambda : ℝ) (u d : E) : ℝ :=
  2 * re ⟪u, d⟫_ℂ - P.hEnergy lambda d

theorem hDualObjective_eq {lambda : ℝ} (hlambda : 0 < lambda) (u d : E) :
    P.hDualObjective lambda u d = P.hMinusEnergy hlambda u -
      P.hEnergy lambda (d - (P.hEquiv hlambda).symm u) := by
  let x := (P.hEquiv hlambda).symm u
  have hx : P.H lambda x = u := P.H_apply_inverse hlambda u
  have hresp : P.hMinusEnergy hlambda u = P.hEnergy lambda x :=
    P.hMinusEnergy_eq_hEnergy_inverse hlambda u
  rw [hresp, P.hEnergy_sub]
  change 2 * re ⟪u, d⟫_ℂ - P.hEnergy lambda d = _
  rw [hx]
  ring

@[simp] theorem hDualObjective_inverse {lambda : ℝ} (hlambda : 0 < lambda)
    (u : E) : P.hDualObjective lambda u ((P.hEquiv hlambda).symm u) =
      P.hMinusEnergy hlambda u := by
  rw [P.hDualObjective_eq hlambda]
  simp [hEnergy]

/-- Real homogeneity of the primal `H`-energy. -/
theorem hEnergy_real_smul (lambda : ℝ) (c : ℝ) (f : E) :
    P.hEnergy lambda ((c : ℂ) • f) = c ^ 2 * P.hEnergy lambda f := by
  simp only [hEnergy, map_smul, inner_smul_left, inner_smul_right]
  simp [pow_two]
  ring

theorem hDualObjective_real_smul (lambda : ℝ) (c : ℝ) (u d : E) :
    P.hDualObjective lambda u ((c : ℂ) • d) =
      2 * c * re ⟪u, d⟫_ℂ - c ^ 2 * P.hEnergy lambda d := by
  rw [hDualObjective, P.hEnergy_real_smul, inner_smul_right]
  simp [mul_assoc]

/-- Inverse-form comparison for the dual energy, with the same correct
inverse direction as `schurResponse_le_of_energy_le`. -/
theorem hMinusEnergy_le_of_energy_le {lambda mu c : ℝ}
    (hlambda : 0 < lambda) (hmu : 0 < mu) (hc : 0 < c)
    (hEnergy : ∀ f : E, P.hEnergy lambda f ≤ c * P.hEnergy mu f)
    (u : E) :
    P.hMinusEnergy hmu u ≤ c * P.hMinusEnergy hlambda u := by
  let x := (P.hEquiv hmu).symm u
  have hx : P.hDualObjective mu u x = P.hMinusEnergy hmu u :=
    P.hDualObjective_inverse hmu u
  have hle : P.hDualObjective lambda u (((c⁻¹ : ℝ) : ℂ) • x) ≤
      P.hMinusEnergy hlambda u := by
    rw [P.hDualObjective_eq]
    exact sub_le_self _ (P.hEnergy_nonneg hlambda.le _)
  have henergy : P.hEnergy lambda x / c ≤ P.hEnergy mu x := by
    apply (div_le_iff₀ hc).2
    simpa only [mul_comm] using hEnergy x
  have hscaled := mul_le_mul_of_nonneg_left hle hc.le
  rw [P.hDualObjective_real_smul] at hscaled
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [← hx]
  change 2 * re ⟪u, x⟫_ℂ - P.hEnergy mu x ≤ _
  calc
    2 * re ⟪u, x⟫_ℂ - P.hEnergy mu x ≤
        2 * re ⟪u, x⟫_ℂ - P.hEnergy lambda x / c := by linarith
    _ = c * (2 * c⁻¹ * re ⟪u, x⟫_ℂ - c⁻¹ ^ 2 * P.hEnergy lambda x) := by
      field_simp
    _ ≤ c * P.hMinusEnergy hlambda u := hscaled

/-- Affine mass comparison of the `H`-energy.  Only the lower comparison
`ρ lambda ≤ mu` is needed; no monotonicity of the nonreversible response is
being assumed. -/
theorem hEnergy_le_inv_mass {rho lambda mu : ℝ} (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hmass : rho * lambda ≤ mu) (f : E) :
    P.hEnergy lambda f ≤ rho⁻¹ * P.hEnergy mu f := by
  have hN : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
  have hD : 0 ≤ -re ⟪P.S f, f⟫_ℂ := neg_nonneg.mpr (P.nonpositive_S f)
  have hmassN : rho * lambda * ‖f‖ ^ 2 ≤ mu * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmass hN
  have hrhoD : rho * (-re ⟪P.S f, f⟫_ℂ) ≤ -re ⟪P.S f, f⟫_ℂ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrho1) hD]
  have hmul : rho * P.hEnergy lambda f ≤ P.hEnergy mu f := by
    simp only [hEnergy, P.re_inner_H_apply]
    nlinarith
  calc
    P.hEnergy lambda f = rho⁻¹ * (rho * P.hEnergy lambda f) := by
      field_simp [ne_of_gt hrho]
    _ ≤ rho⁻¹ * P.hEnergy mu f :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hrho.le)

/-- The two Schur-energy comparisons at masses `rho * lambda ≤ mu ≤ lambda`.
They encode `rho K_lambda ≤ K_mu ≤ rho⁻¹ K_lambda` in quadratic-form form. -/
theorem schurEnergy_mass_sandwich {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) :
    (∀ f : E, P.schurEnergy hlambda f ≤
      rho⁻¹ * P.schurEnergy (lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower) f) ∧
    (∀ f : E, P.schurEnergy (lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower) f ≤
      rho⁻¹ * P.schurEnergy hlambda f) := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have hrhomulambda : rho * mu ≤ lambda := by
    calc
      rho * mu ≤ 1 * mu := mul_le_mul_of_nonneg_right hrho1 hmu.le
      _ = mu := one_mul _
      _ ≤ lambda := hmass_upper
  have hHlammu : ∀ f : E, P.hEnergy lambda f ≤ rho⁻¹ * P.hEnergy mu f :=
    P.hEnergy_le_inv_mass hrho hrho1 hmass_lower
  have hHmulam : ∀ f : E, P.hEnergy mu f ≤ rho⁻¹ * P.hEnergy lambda f :=
    P.hEnergy_le_inv_mass hrho hrho1 hrhomulambda
  have hDmulam : ∀ u : E, P.hMinusEnergy hmu u ≤
      rho⁻¹ * P.hMinusEnergy hlambda u :=
    P.hMinusEnergy_le_of_energy_le hlambda hmu (inv_pos.mpr hrho) hHlammu
  have hDlammu : ∀ u : E, P.hMinusEnergy hlambda u ≤
      rho⁻¹ * P.hMinusEnergy hmu u :=
    P.hMinusEnergy_le_of_energy_le hmu hlambda (inv_pos.mpr hrho) hHmulam
  refine ⟨?_, ?_⟩
  · intro f
    have h1 := hHlammu f
    have h2 := hDlammu (P.A f)
    unfold schurEnergy
    nlinarith
  · intro f
    have h1 := hHmulam f
    have h2 := hDmulam (P.A f)
    unfold schurEnergy
    nlinarith

/-- **Mass interpolation for the massive response.**  For
`0 < rho ≤ 1` and `rho lambda ≤ mu ≤ lambda`, the inverse Schur responses
are comparable with factor `rho⁻¹`.  Via
`resolventQuadratic_eq_schurResponse`, the same holds for the original
nonreversible resolvent quadratic form. -/
theorem resolventQuadratic_mass_comparison {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : E) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    P.resolventQuadratic hmu V ≤ rho⁻¹ * P.resolventQuadratic hlambda V ∧
    P.resolventQuadratic hlambda V ≤ rho⁻¹ * P.resolventQuadratic hmu V := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  obtain ⟨hE1, hE2⟩ := P.schurEnergy_mass_sandwich hlambda hrho hrho1
    hmass_lower hmass_upper
  dsimp only
  simp only [P.resolventQuadratic_eq_schurResponse]
  exact ⟨P.schurResponse_le_of_energy_le hlambda hmu (inv_pos.mpr hrho) hE1 V,
    P.schurResponse_le_of_energy_le hmu hlambda (inv_pos.mpr hrho) hE2 V⟩

/-- Two-pair version of inverse-form comparison; no relation between the
symmetric or skew operators is needed beyond the stated energy inequality. -/
theorem schurResponse_le_of_energy_le_two (Q : DissipativeSkewPair E)
    {lambda mu c : ℝ} (hlambda : 0 < lambda) (hmu : 0 < mu) (hc : 0 < c)
    (hEnergy : ∀ f : E, P.schurEnergy hlambda f ≤ c * Q.schurEnergy hmu f)
    (V : E) : Q.schurResponse hmu V ≤ c * P.schurResponse hlambda V := by
  let x := (Q.schurEquiv hmu).symm V
  have hx : Q.schurObjective hmu V x = Q.schurResponse hmu V :=
    Q.schurObjective_inverse hmu V
  have hle : P.schurObjective hlambda V (((c⁻¹ : ℝ) : ℂ) • x) ≤
      P.schurResponse hlambda V := by
    rw [P.schurObjective_eq]
    exact sub_le_self _ (P.schurEnergy_nonneg hlambda _)
  have henergy : P.schurEnergy hlambda x / c ≤ Q.schurEnergy hmu x := by
    apply (div_le_iff₀ hc).2
    simpa only [mul_comm] using hEnergy x
  have hscaled := mul_le_mul_of_nonneg_left hle hc.le
  rw [P.schurObjective_real_smul] at hscaled
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [← hx]
  change 2 * re ⟪V, x⟫_ℂ - Q.schurEnergy hmu x ≤ _
  calc
    2 * re ⟪V, x⟫_ℂ - Q.schurEnergy hmu x ≤
        2 * re ⟪V, x⟫_ℂ - P.schurEnergy hlambda x / c := by linarith
    _ = c * (2 * c⁻¹ * re ⟪V, x⟫_ℂ - c⁻¹ ^ 2 * P.schurEnergy hlambda x) := by
      field_simp
    _ ≤ c * P.schurResponse hlambda V := hscaled

/-- Multiply only the symmetric coefficient by a nonnegative real rate.
The skew operator is unchanged, exactly as in the return to rate one. -/
def scaleSymmetric (nu : ℝ) (hnu : 0 ≤ nu) : DissipativeSkewPair E where
  S := (nu : ℂ) • P.S
  A := P.A
  selfAdjoint_S := by
    exact (by simp [IsSelfAdjoint] : IsSelfAdjoint (nu : ℂ)).smul P.selfAdjoint_S
  nonpositive_S := by
    intro x
    simp only [smul_apply, inner_smul_left]
    simpa using mul_nonpos_of_nonneg_of_nonpos hnu (P.nonpositive_S x)
  skewAdjoint_A := P.skewAdjoint_A

@[simp] theorem scaleSymmetric_A (nu : ℝ) (hnu : 0 ≤ nu) :
    (P.scaleSymmetric nu hnu).A = P.A := rfl

/-- Symmetric-rate identity `H_nu(nu * lambda) = nu H_lambda`. -/
theorem scaleSymmetric_H (nu lambda : ℝ) (hnu : 0 ≤ nu) :
    (P.scaleSymmetric nu hnu).H (nu * lambda) = (nu : ℂ) • P.H lambda := by
  simp only [H, scaleSymmetric, Complex.ofReal_mul]
  module

/-- Primal energy under symmetric-rate scaling. -/
theorem scaleSymmetric_hEnergy (nu lambda : ℝ) (hnu : 0 ≤ nu) (f : E) :
    (P.scaleSymmetric nu hnu).hEnergy (nu * lambda) f =
      nu * P.hEnergy lambda f := by
  rw [hEnergy, hEnergy, P.scaleSymmetric_H]
  simp only [smul_apply, inner_smul_left]
  simp

/-- Inverse of the scaled symmetric operator. -/
theorem scaleSymmetric_hInverse {nu lambda : ℝ} (hnu : 0 < nu)
    (hlambda : 0 < lambda) (u : E) :
    ((P.scaleSymmetric nu hnu.le).hEquiv (mul_pos hnu hlambda)).symm u =
      ((nu⁻¹ : ℝ) : ℂ) • (P.hEquiv hlambda).symm u := by
  apply ((P.scaleSymmetric nu hnu.le).H_bijective (mul_pos hnu hlambda)).1
  rw [(P.scaleSymmetric nu hnu.le).H_apply_inverse]
  rw [P.scaleSymmetric_H]
  simp only [map_smul, smul_apply, smul_smul]
  rw [show ((nu⁻¹ : ℝ) : ℂ) * (nu : ℂ) = 1 by simp [ne_of_gt hnu]]
  simp [P.H_apply_inverse]

/-- Dual energy under symmetric-rate scaling: this term acquires `nu⁻¹`,
not `nu`. -/
theorem scaleSymmetric_hMinusEnergy {nu lambda : ℝ} (hnu : 0 < nu)
    (hlambda : 0 < lambda) (u : E) :
    (P.scaleSymmetric nu hnu.le).hMinusEnergy (mul_pos hnu hlambda) u =
      nu⁻¹ * P.hMinusEnergy hlambda u := by
  rw [hMinusEnergy, hMinusEnergy, P.scaleSymmetric_hInverse hnu hlambda,
    inner_smul_right]
  simp

/-- Exact scaled Schur energy. -/
theorem scaleSymmetric_schurEnergy {nu lambda : ℝ} (hnu : 0 < nu)
    (hlambda : 0 < lambda) (f : E) :
    (P.scaleSymmetric nu hnu.le).schurEnergy (mul_pos hnu hlambda) f =
      nu * P.hEnergy lambda f + nu⁻¹ * P.hMinusEnergy hlambda (P.A f) := by
  rw [schurEnergy, P.scaleSymmetric_hEnergy nu lambda hnu.le,
    P.scaleSymmetric_hMinusEnergy hnu hlambda, P.scaleSymmetric_A]

/-- For `1 ≤ nu`, the scaled Schur energy lies between `nu⁻¹` and `nu`
times the rate-one energy. -/
theorem scaleSymmetric_schurEnergy_sandwich {nu lambda : ℝ}
    (hnu : 1 ≤ nu) (hlambda : 0 < lambda) (f : E) :
    nu⁻¹ * P.schurEnergy hlambda f ≤
        (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).schurEnergy
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) f ∧
      (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).schurEnergy
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) f ≤
        nu * P.schurEnergy hlambda f := by
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hcoef : nu⁻¹ ≤ nu := (inv_le_one_of_one_le₀ hnu).trans hnu
  have hH : 0 ≤ P.hEnergy lambda f := P.hEnergy_nonneg hlambda.le f
  have hD : 0 ≤ P.hMinusEnergy hlambda (P.A f) :=
    P.hMinusEnergy_nonneg hlambda (P.A f)
  have hHlo : nu⁻¹ * P.hEnergy lambda f ≤ nu * P.hEnergy lambda f :=
    mul_le_mul_of_nonneg_right hcoef hH
  have hDhi : nu⁻¹ * P.hMinusEnergy hlambda (P.A f) ≤
      nu * P.hMinusEnergy hlambda (P.A f) :=
    mul_le_mul_of_nonneg_right hcoef hD
  rw [P.scaleSymmetric_schurEnergy hnu0 hlambda]
  unfold schurEnergy
  constructor <;> nlinarith

/-- **Deterministic symmetric-coefficient reduction.**  At mass `nu*lambda`,
the response with symmetric coefficient `nu` and unchanged skew coefficient
is comparable to the rate-one response at mass `lambda`, with the exact
factors `nu⁻¹` and `nu` used in the proof of `thm:main`. -/
theorem scaleSymmetric_schurResponse_comparison {nu lambda : ℝ}
    (hnu : 1 ≤ nu) (hlambda : 0 < lambda) (V : E) :
    nu⁻¹ * P.schurResponse hlambda V ≤
        (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).schurResponse
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) V ∧
      (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).schurResponse
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) V ≤
        nu * P.schurResponse hlambda V := by
  have hnu0 : 0 < nu := lt_of_lt_of_le zero_lt_one hnu
  have hmass : 0 < nu * lambda := mul_pos hnu0 hlambda
  have hSand := P.scaleSymmetric_schurEnergy_sandwich hnu hlambda
  have hElo := fun f ↦ (hSand f).1
  have hEhi := fun f ↦ (hSand f).2
  have hEbase : ∀ f : E, P.schurEnergy hlambda f ≤
      nu * (P.scaleSymmetric nu hnu0.le).schurEnergy hmass f := by
    intro f
    calc
      P.schurEnergy hlambda f = nu * (nu⁻¹ * P.schurEnergy hlambda f) := by
        field_simp [ne_of_gt hnu0]
      _ ≤ nu * (P.scaleSymmetric nu hnu0.le).schurEnergy hmass f :=
        mul_le_mul_of_nonneg_left (hElo f) hnu0.le
  have hbase_le : P.schurResponse hlambda V ≤
      nu * (P.scaleSymmetric nu hnu0.le).schurResponse hmass V :=
    (P.scaleSymmetric nu hnu0.le).schurResponse_le_of_energy_le_two P
      hmass hlambda hnu0 hEhi V
  have hscaled_le : (P.scaleSymmetric nu hnu0.le).schurResponse hmass V ≤
      nu * P.schurResponse hlambda V :=
    P.schurResponse_le_of_energy_le_two (P.scaleSymmetric nu hnu0.le)
      hlambda hmass hnu0 hEbase V
  constructor
  · calc
      nu⁻¹ * P.schurResponse hlambda V ≤
          nu⁻¹ * (nu * (P.scaleSymmetric nu hnu0.le).schurResponse hmass V) :=
        mul_le_mul_of_nonneg_left hbase_le (inv_nonneg.mpr hnu0.le)
      _ = (P.scaleSymmetric nu hnu0.le).schurResponse hmass V := by
        field_simp [ne_of_gt hnu0]
  · exact hscaled_le

/-- The same reduction for the original nonreversible resolvent quadratic
form.  This is the `nu → 1` step, not a proof of any cutoff estimate. -/
theorem scaleSymmetric_resolventQuadratic_comparison {nu lambda : ℝ}
    (hnu : 1 ≤ nu) (hlambda : 0 < lambda) (V : E) :
    nu⁻¹ * P.resolventQuadratic hlambda V ≤
        (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).resolventQuadratic
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) V ∧
      (P.scaleSymmetric nu (lt_of_lt_of_le zero_lt_one hnu).le).resolventQuadratic
          (mul_pos (lt_of_lt_of_le zero_lt_one hnu) hlambda) V ≤
        nu * P.resolventQuadratic hlambda V := by
  have h := P.scaleSymmetric_schurResponse_comparison hnu hlambda V
  simpa only [resolventQuadratic_eq_schurResponse] using h

/-- Residual control in the energy norm.  With `V = -F_i`, the residual
`P.minus lambda u - V` is exactly `(m+L)u + F_i` in the source notation. -/
theorem hEnergy_approximation_le_hMinusEnergy {lambda : ℝ}
    (hlambda : 0 < lambda) (V u : E) :
    P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) ≤
      P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  let v := (P.minusEquiv hlambda).symm V
  let d := u - v
  let r := P.minus lambda u - V
  have hv : P.minus lambda v = V := P.minus_apply_inverse hlambda V
  have hr : P.minus lambda d = r := by
    dsimp [d, r]
    rw [map_sub, hv]
  have hEd : P.hEnergy lambda d = re ⟪r, d⟫_ℂ := by
    rw [← hr]
    simp only [hEnergy, minus, sub_apply, inner_sub_left, map_sub,
      P.re_inner_A_self, sub_zero]
  have hb : P.hDualObjective lambda r d ≤ P.hMinusEnergy hlambda r := by
    rw [P.hDualObjective_eq]
    exact sub_le_self _ (P.hEnergy_nonneg hlambda.le _)
  rw [hDualObjective, ← hEd] at hb
  linarith

/-- Coercive mass-norm consequence of residual control. -/
theorem energy_approximation_coercive {lambda : ℝ}
    (hlambda : 0 < lambda) (V u : E) :
    lambda * ‖u - (P.minusEquiv hlambda).symm V‖ ^ 2 ≤
      P.hMinusEnergy hlambda (P.minus lambda u - V) :=
  (P.hEnergy_lower lambda _).trans (P.hEnergy_approximation_le_hMinusEnergy hlambda V u)

/-- Expansion of the `H`-energy on a sum. -/
theorem hEnergy_add (lambda : ℝ) (f g : E) :
    P.hEnergy lambda (f + g) = P.hEnergy lambda f +
      2 * re ⟪P.H lambda f, g⟫_ℂ + P.hEnergy lambda g := by
  have hcross : re ⟪P.H lambda g, f⟫_ℂ = re ⟪P.H lambda f, g⟫_ℂ :=
    (P.re_inner_H_symm lambda g f).trans (inner_re_symm g (P.H lambda f))
  simp only [hEnergy, map_add, inner_add_left, inner_add_right, map_add]
  rw [hcross]
  ring

theorem hEnergy_real_smul_sub (lambda : ℝ) (c : ℝ) (x y : E) :
    P.hEnergy lambda ((c : ℂ) • x - y) = c ^ 2 * P.hEnergy lambda x -
      2 * c * re ⟪P.H lambda x, y⟫_ℂ + P.hEnergy lambda y := by
  rw [P.hEnergy_sub, P.hEnergy_real_smul]
  have hcross : re ⟪P.H lambda y, x⟫_ℂ = re ⟪P.H lambda x, y⟫_ℂ :=
    (P.re_inner_H_symm lambda y x).trans (inner_re_symm y (P.H lambda x))
  have hsmul : re ⟪P.H lambda y, (c : ℂ) • x⟫_ℂ =
      c * re ⟪P.H lambda y, x⟫_ℂ := by
    rw [inner_smul_right]
    simp
  rw [hsmul, hcross]
  ring

theorem hEnergy_real_smul_add (lambda : ℝ) (c : ℝ) (x y : E) :
    P.hEnergy lambda ((c : ℂ) • x + y) = c ^ 2 * P.hEnergy lambda x +
      2 * c * re ⟪P.H lambda x, y⟫_ℂ + P.hEnergy lambda y := by
  rw [P.hEnergy_add, P.hEnergy_real_smul]
  have hsmul : re ⟪P.H lambda ((c : ℂ) • x), y⟫_ℂ =
      c * re ⟪P.H lambda x, y⟫_ℂ := by
    simp only [map_smul, inner_smul_left]
    simp
  rw [hsmul]
  ring

/-- Cauchy--Young for the positive `H`-form, in an arbitrary real
homogeneous form convenient for later optimization over `epsilon`. -/
theorem two_abs_re_inner_H_le {lambda epsilon : ℝ} (hlambda : 0 < lambda)
    (hepsilon : 0 < epsilon) (x y : E) :
    2 * |re ⟪P.H lambda x, y⟫_ℂ| ≤
      epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y := by
  have hp := P.hEnergy_nonneg hlambda.le ((epsilon : ℂ) • x + y)
  have hm := P.hEnergy_nonneg hlambda.le ((epsilon : ℂ) • x - y)
  change 0 ≤ P.hEnergy lambda ((epsilon : ℂ) • x + y) at hp
  change 0 ≤ P.hEnergy lambda ((epsilon : ℂ) • x - y) at hm
  rw [P.hEnergy_real_smul_add] at hp
  rw [P.hEnergy_real_smul_sub] at hm
  have hcross : 2 * epsilon * re ⟪P.H lambda x, y⟫_ℂ ≤
      epsilon ^ 2 * P.hEnergy lambda x + P.hEnergy lambda y := by linarith
  have hcross_neg : -(2 * epsilon) * re ⟪P.H lambda x, y⟫_ℂ ≤
      epsilon ^ 2 * P.hEnergy lambda x + P.hEnergy lambda y := by linarith
  have hup : 2 * re ⟪P.H lambda x, y⟫_ℂ ≤
      epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y := by
    calc
      2 * re ⟪P.H lambda x, y⟫_ℂ =
          epsilon⁻¹ * (2 * epsilon * re ⟪P.H lambda x, y⟫_ℂ) := by
        field_simp [ne_of_gt hepsilon]
      _ ≤ epsilon⁻¹ * (epsilon ^ 2 * P.hEnergy lambda x +
          P.hEnergy lambda y) :=
        mul_le_mul_of_nonneg_left hcross (inv_nonneg.mpr hepsilon.le)
      _ = epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y := by
        field_simp [ne_of_gt hepsilon]
  have hdn : -(2 * re ⟪P.H lambda x, y⟫_ℂ) ≤
      epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y := by
    calc
      -(2 * re ⟪P.H lambda x, y⟫_ℂ) =
          epsilon⁻¹ * (-(2 * epsilon) * re ⟪P.H lambda x, y⟫_ℂ) := by
        field_simp [ne_of_gt hepsilon]
      _ ≤ epsilon⁻¹ * (epsilon ^ 2 * P.hEnergy lambda x +
          P.hEnergy lambda y) :=
        mul_le_mul_of_nonneg_left hcross_neg (inv_nonneg.mpr hepsilon.le)
      _ = epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y := by
        field_simp [ne_of_gt hepsilon]
  have habs : |re ⟪P.H lambda x, y⟫_ℂ| ≤
      (epsilon * P.hEnergy lambda x + epsilon⁻¹ * P.hEnergy lambda y) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Exact energy-difference identity for an arbitrary approximate solution. -/
theorem hEnergy_approx_sub_response {lambda : ℝ} (hlambda : 0 < lambda)
    (V u : E) :
    P.hEnergy lambda u - P.resolventQuadratic hlambda V =
      2 * re ⟪P.H lambda u,
        u - (P.minusEquiv hlambda).symm V⟫_ℂ -
      P.hEnergy lambda (u - (P.minusEquiv hlambda).symm V) := by
  let v := (P.minusEquiv hlambda).symm V
  let d := u - v
  have hv : v = u - d := by dsimp [d]; abel
  have hsub := P.hEnergy_sub lambda u d
  rw [← hv] at hsub
  have hcross : re ⟪P.H lambda d, u⟫_ℂ = re ⟪P.H lambda u, d⟫_ℂ :=
    (P.re_inner_H_symm lambda d u).trans (inner_re_symm d (P.H lambda u))
  rw [hcross] at hsub
  rw [P.resolventQuadratic_eq_hEnergy]
  change P.hEnergy lambda u - P.hEnergy lambda v = _
  change _ = 2 * re ⟪P.H lambda u, d⟫_ℂ - P.hEnergy lambda d
  linarith

/-- **Quantitative response perturbation from a dual residual bound.**
This is the final algebraic part of `celmass2`: residual control gives both
energy-difference control and the cross-term estimate.  The free positive
`epsilon` can be optimized later; no square-root normalization is hidden. -/
theorem abs_hEnergy_sub_response_le {lambda epsilon : ℝ}
    (hlambda : 0 < lambda) (hepsilon : 0 < epsilon) (V u : E) :
    |P.hEnergy lambda u - P.resolventQuadratic hlambda V| ≤
      epsilon * P.hEnergy lambda u + (1 + epsilon⁻¹) *
        P.hMinusEnergy hlambda (P.minus lambda u - V) := by
  let d := u - (P.minusEquiv hlambda).symm V
  let r := P.minus lambda u - V
  have hd : P.hEnergy lambda d ≤ P.hMinusEnergy hlambda r :=
    P.hEnergy_approximation_le_hMinusEnergy hlambda V u
  have hd0 : 0 ≤ P.hEnergy lambda d := P.hEnergy_nonneg hlambda.le d
  have hy := P.two_abs_re_inner_H_le hlambda hepsilon u d
  have hid := P.hEnergy_approx_sub_response hlambda V u
  change |P.hEnergy lambda u - P.resolventQuadratic hlambda V| ≤ _
  have htri : |2 * re ⟪P.H lambda u, d⟫_ℂ - P.hEnergy lambda d| ≤
      2 * |re ⟪P.H lambda u, d⟫_ℂ| + P.hEnergy lambda d := by
    calc
      |2 * re ⟪P.H lambda u, d⟫_ℂ - P.hEnergy lambda d| ≤
          |2 * re ⟪P.H lambda u, d⟫_ℂ| + |P.hEnergy lambda d| := abs_sub _ _
      _ = 2 * |re ⟪P.H lambda u, d⟫_ℂ| + P.hEnergy lambda d := by
        rw [abs_of_nonneg hd0, abs_mul]
        norm_num
  rw [hid]
  have heps0 : 0 ≤ epsilon⁻¹ := inv_nonneg.mpr hepsilon.le
  nlinarith [mul_le_mul_of_nonneg_left hd heps0]

/-- The variational formula stated directly for the original nonreversible
resolvent quadratic form. -/
theorem resolventQuadratic_isGreatest {lambda : ℝ} (hlambda : 0 < lambda)
    (V : E) : IsGreatest (Set.range (P.schurObjective hlambda V))
      (P.resolventQuadratic hlambda V) := by
  rw [P.resolventQuadratic_eq_schurResponse]
  exact P.schurResponse_isGreatest hlambda V

/-- Factor form of `resolventQuadratic_mass_comparison`. -/
theorem resolventQuadratic_mass_comparison_factors {rho lambda mu : ℝ}
    (hlambda : 0 < lambda) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmass_lower : rho * lambda ≤ mu) (hmass_upper : mu ≤ lambda) (V : E) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    rho * P.resolventQuadratic hlambda V ≤ P.resolventQuadratic hmu V ∧
    P.resolventQuadratic hmu V ≤ rho⁻¹ * P.resolventQuadratic hlambda V := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  have h := P.resolventQuadratic_mass_comparison hlambda hrho hrho1
    hmass_lower hmass_upper V
  dsimp only at h ⊢
  refine ⟨?_, h.1⟩
  calc
    rho * P.resolventQuadratic hlambda V ≤
        rho * (rho⁻¹ * P.resolventQuadratic hmu V) :=
      mul_le_mul_of_nonneg_left h.2 hrho.le
    _ = P.resolventQuadratic hmu V := by field_simp [ne_of_gt hrho]

end SquareIce.Analysis.DissipativeSkewPair
