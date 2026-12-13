import Mathlib.Probability.Distributions.Exponential

/-!
# First moments of the exponential law

The pinned Mathlib 4.33.1 exponential distribution API supplies the density and
CDF but not the first moment. This file proves the mean and its integrability
from the gamma density. The integration mechanism is adapted, with new proofs
for the pinned toolchain, from `MathlibExt/Probability/Distributions/
ExponentialMoments.lean` and `MathlibExt/Probability/Distributions/Gamma.lean`
in facebookresearch/atlas-lean at commit
`640a566a380c30f7eaa05a9349e635d32ca710bf` (Apache-2.0).
-/

open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal NNReal Nat BigOperators

namespace SquareIce.Probability

noncomputable section

private lemma toReal_gammaPDF_aux {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaPDF a r x).toReal = gammaPDFReal a r x := by
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]

private lemma measurable_gammaPDF_aux (a r : ℝ) : Measurable (gammaPDF a r) :=
  Measurable.ennreal_ofReal (measurable_gammaPDFReal a r)

private lemma gammaPDF_lt_top_aux (a r : ℝ) (x : ℝ) : gammaPDF a r x < ∞ := by
  simp [gammaPDF]

private lemma integral_gammaMeasure_eq_integral_smul_aux {a r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(gammaMeasure a r) =
      ∫ x, (gammaPDF a r x).toReal • f x ∂volume := by
  rw [gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDF_aux a r)
      (ae_of_all _ fun _ => gammaPDF_lt_top_aux a r _)]

private theorem integrable_gammaMeasure_iff_aux {a r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (gammaMeasure a r) ↔
      Integrable (fun x => (gammaPDF a r x).toReal • g x) volume := by
  rw [gammaMeasure]
  exact integrable_withDensity_iff_integrable_smul' (measurable_gammaPDF_aux a r)
    (ae_of_all _ fun _ => gammaPDF_lt_top_aux a r _)

/-- Integrability of the scaled gamma integrand on the positive half-line. -/
private theorem integrableOn_rpow_mul_exp_neg_mul_Ioi_aux {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(s * x))) (Ioi 0) := by
  have hbase : IntegrableOn (fun y : ℝ => y ^ (a - 1) * Real.exp (-y)) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent ha
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [mul_comm]
  have hcomp : IntegrableOn
      (fun x : ℝ => (s * x) ^ (a - 1) * Real.exp (-(s * x))) (Ioi 0) := by
    have hiff := integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ (a - 1) * Real.exp (-y)) (0 : ℝ) hs
    simp only [mul_zero] at hiff
    exact hiff.mpr hbase
  have hfactor : ∀ x : ℝ, 0 < x →
      x ^ (a - 1) * Real.exp (-(s * x)) =
        (s ^ (a - 1))⁻¹ * ((s * x) ^ (a - 1) * Real.exp (-(s * x))) := by
    intro x hx
    have hmul : (s * x) ^ (a - 1) = s ^ (a - 1) * x ^ (a - 1) :=
      Real.mul_rpow hs.le hx.le
    have hs0 : s ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp
    rw [hmul]
    ring
  have hconst : IntegrableOn
      (fun x : ℝ => (s ^ (a - 1))⁻¹ * ((s * x) ^ (a - 1) * Real.exp (-(s * x))))
      (Ioi 0) := hcomp.const_mul _
  refine hconst.congr_fun (fun x hx => ?_) measurableSet_Ioi
  exact (hfactor x hx).symm

private lemma gammaPDFReal_one_eq_indicator_aux {r : ℝ} (f : ℝ → ℝ) :
    (fun x => gammaPDFReal 1 r x * f x) =
      (Ici (0 : ℝ)).indicator (fun x => r * exp (-(r * x)) * f x) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [gammaPDFReal, hx]
  · simp [gammaPDFReal, hx]

private theorem integral_expMeasure_eq_setIntegral_aux {r : ℝ} (hr : 0 < r)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂(expMeasure r) = ∫ x in Ioi 0, r * exp (-(r * x)) * f x := by
  rw [expMeasure, integral_gammaMeasure_eq_integral_smul_aux]
  simp_rw [toReal_gammaPDF_aux one_pos hr, smul_eq_mul]
  rw [gammaPDFReal_one_eq_indicator_aux, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]

private theorem integrable_expMeasure_iff_aux {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} :
    Integrable f (expMeasure r) ↔
      IntegrableOn (fun x => r * exp (-(r * x)) * f x) (Ioi 0) := by
  rw [expMeasure, integrable_gammaMeasure_iff_aux]
  simp_rw [toReal_gammaPDF_aux one_pos hr, smul_eq_mul]
  rw [gammaPDFReal_one_eq_indicator_aux, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]

private lemma pow_eq_rpow_mul_exp_aux (r x : ℝ) (n : ℕ) :
    r * exp (-(r * x)) * x ^ n =
      r * (x ^ (((n + 1 : ℕ) : ℝ) - 1) * exp (-(r * x))) := by
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, rpow_natCast]
  ring

/-- Every nonnegative-integer moment of a positive-rate exponential law is
integrable. Only the first moment is needed for the square-ice holding law. -/
theorem integrable_pow_expMeasure_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x => x ^ n) (expMeasure r) := by
  rw [integrable_expMeasure_iff_aux hr]
  have h : IntegrableOn
      (fun x => r * (x ^ (((n + 1 : ℕ) : ℝ) - 1) * exp (-(r * x)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi_aux
      (a := ((n + 1 : ℕ) : ℝ)) (by positivity) hr).const_mul r
  exact h.congr_fun (fun x _ => (pow_eq_rpow_mul_exp_aux r x n).symm) measurableSet_Ioi

/-- Exact `n`-th moment of a positive-rate exponential law. -/
theorem integral_pow_expMeasure_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂(expMeasure r) = (n.factorial : ℝ) / r ^ n := by
  rw [integral_expMeasure_eq_setIntegral_aux hr,
    setIntegral_congr_fun measurableSet_Ioi (fun x _ => pow_eq_rpow_mul_exp_aux r x n),
    integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
  rw [Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast]
  rw [one_div, inv_pow, pow_succ]
  field_simp

/-- The identity is integrable against a positive-rate exponential law. -/
theorem integrable_id_expMeasure_of_pos {r : ℝ} (hr : 0 < r) :
    Integrable id (expMeasure r) := by
  simpa [Function.id_def] using integrable_pow_expMeasure_of_pos hr 1

/-- The mean of the exponential law of rate `r > 0` is `r⁻¹`. -/
theorem integral_id_expMeasure_of_pos {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(expMeasure r) = r⁻¹ := by
  simpa using integral_pow_expMeasure_of_pos hr 1

/-- The square-ice source holding law has mean one half. -/
theorem integral_id_expMeasure_two :
    ∫ x, x ∂(expMeasure (2 : ℝ)) = (1 / 2 : ℝ) := by
  rw [integral_id_expMeasure_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Integrability of the square-ice source holding coordinate. -/
theorem integrable_id_expMeasure_two : Integrable id (expMeasure (2 : ℝ)) :=
  integrable_id_expMeasure_of_pos (by norm_num)

/-- Laplace transform of a holding time. The parameter may be negative
as long as the resulting exponential rate stays positive. -/
theorem expMeasure_laplace {r c : ℝ} (hr : 0 < r) (hc : 0 < r + c) :
    Integrable (fun x => exp (-(c * x))) (expMeasure r) ∧
      (∫ x, exp (-(c * x)) ∂expMeasure r) = r / (r + c) := by
  have h : (∫ x, exp (-(c * x)) ∂expMeasure r) = r / (r + c) := by
    have h₁ := integral_pow_expMeasure_of_pos hc 0
    rw [integral_expMeasure_eq_setIntegral_aux hc] at h₁
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h₁
    rw [integral_expMeasure_eq_setIntegral_aux hr]
    have he (x : ℝ) : r * exp (-(r * x)) * exp (-(c * x)) =
        r / (r + c) * ((r + c) * exp (-((r + c) * x))) := by
      rw [mul_assoc, ← exp_add, ← neg_add, ← add_mul]
      field_simp
    simp_rw [he]
    rw [integral_const_mul, h₁, mul_one]
  exact ⟨Integrable.of_integral_ne_zero (by rw [h]; exact (div_pos hr hc).ne'), h⟩

end

end SquareIce.Probability
