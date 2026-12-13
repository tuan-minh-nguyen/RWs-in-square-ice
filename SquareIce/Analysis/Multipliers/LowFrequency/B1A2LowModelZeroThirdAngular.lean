import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowModelZeroAngular

/-!
# Cubic angular bounds for the literal zero low-frequency model

This module computes the four third partial derivatives of the local Riesz
factor. The estimates are weighted by the third power of the Euclidean
frequency radius and are uniform in the positive mass. The cutoff is exactly
one on the tight core, so the same bounds apply to the literal zero model
there. No pointwise Fourier-kernel decay or weak endpoint is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Third pure-`x` derivative of the real local Riesz factor. -/
def b1A2LocalRieszRealDxxx (μ x y : ℝ) : ℝ :=
  -8 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) / b1A2LocalDenominator μ x y ^ 2) -
    24 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
        (Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) / b1A2LocalDenominator μ x y ^ 3) +
    48 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * x) ^ 3 * Real.cos (2 * Real.pi * x) ^ 3 *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) / b1A2LocalDenominator μ x y ^ 4)

/-- Third pure-`y` derivative of the real local Riesz factor. -/
def b1A2LocalRieszRealDyyy (μ x y : ℝ) : ℝ :=
  8 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
        Real.sin (2 * Real.pi * x) ^ 2 / b1A2LocalDenominator μ x y ^ 2) +
    24 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) *
        (Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2) *
        Real.sin (2 * Real.pi * x) ^ 2 / b1A2LocalDenominator μ x y ^ 3) -
    48 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * y) ^ 3 * Real.cos (2 * Real.pi * y) ^ 3 *
        Real.sin (2 * Real.pi * x) ^ 2 / b1A2LocalDenominator μ x y ^ 4)

/-- Third derivative with two `x` derivatives and one `y` derivative. -/
def b1A2LocalRieszRealDxxy (μ x y : ℝ) : ℝ :=
  4 * (2 * Real.pi) ^ 3 *
      ((Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) *
        Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) /
          b1A2LocalDenominator μ x y ^ 2) -
    8 * (2 * Real.pi) ^ 3 *
      ((Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2) *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) *
        Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) /
          b1A2LocalDenominator μ x y ^ 3) -
    16 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
        Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) /
          b1A2LocalDenominator μ x y ^ 3) +
    48 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
        (μ + Real.sin (2 * Real.pi * y) ^ 2) *
        Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) /
          b1A2LocalDenominator μ x y ^ 4)

/-- Third derivative with one `x` derivative and two `y` derivatives. -/
def b1A2LocalRieszRealDxyy (μ x y : ℝ) : ℝ :=
  -4 * (2 * Real.pi) ^ 3 *
      ((Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2) *
        Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) /
          b1A2LocalDenominator μ x y ^ 2) +
    8 * (2 * Real.pi) ^ 3 *
      ((Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2) *
        Real.sin (2 * Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * x) / b1A2LocalDenominator μ x y ^ 3) +
    16 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 *
        Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) /
          b1A2LocalDenominator μ x y ^ 3) -
    48 * (2 * Real.pi) ^ 3 *
      (Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 *
        Real.sin (2 * Real.pi * x) ^ 2 * Real.sin (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * x) / b1A2LocalDenominator μ x y ^ 4)

/-- Complex-valued third derivative tower. -/
def b1A2LocalRieszDxxx (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxxx μ x y
def b1A2LocalRieszDyyy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDyyy μ x y
def b1A2LocalRieszDxxy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxxy μ x y
def b1A2LocalRieszDxyy (μ : ℝ) (x y : ℝ) : ℂ := b1A2LocalRieszRealDxyy μ x y

lemma hasDerivAt_b1A2LocalRieszRealDxxx {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDxx μ t y)
      (b1A2LocalRieszRealDxxx μ x y) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hc := hasDerivAt_cos_phase_angle x
  have hB : HasDerivAt
      (fun t => Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2)
      (-4 * (2 * Real.pi) * Real.sin (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * x)) x := by
    have h := (hc.pow 2).sub (hs.pow 2)
    simp only [pow_one, Nat.cast_ofNat,
      Nat.reduceSub] at h
    convert h using 1 <;> try rfl
    all_goals ring
  have hN : HasDerivAt (fun _ : ℝ => μ + Real.sin (2 * Real.pi * y) ^ 2) 0 x :=
    hasDerivAt_const x _
  have hD := hasDerivAt_b1A2LocalDenominator_x μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h₁ := ((hB.mul hN).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (2 * (2 * Real.pi) ^ 2)
  have h₂ := ((((hs.pow 2).mul (hc.pow 2)).mul hN).div (hD.pow 3)
    (pow_ne_zero 3 hD0)).const_mul (-8 * (2 * Real.pi) ^ 2)
  have h := h₁.add h₂
  unfold b1A2LocalRieszRealDxx b1A2LocalRieszRealDxxx
  convert h using 1 <;> try rfl
  case e'_8 =>
    funext t
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
    field_simp [hD0]
    ring


lemma hasDerivAt_cos_sq_sub_sin_sq_phase (x : ℝ) :
    HasDerivAt
      (fun t => Real.cos (2 * Real.pi * t) ^ 2 - Real.sin (2 * Real.pi * t) ^ 2)
      (-4 * (2 * Real.pi) * Real.sin (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * x)) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hc := hasDerivAt_cos_phase_angle x
  have h := (hc.pow 2).sub (hs.pow 2)
  simp only [pow_one, Nat.cast_ofNat,
    Nat.reduceSub] at h
  convert h using 1 <;> try rfl
  all_goals ring

lemma hasDerivAt_b1A2LocalRieszRealDyyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDyy μ x t)
      (b1A2LocalRieszRealDyyy μ x y) y := by
  have hs := hasDerivAt_sin_phase_angle y
  have hc := hasDerivAt_cos_phase_angle y
  have hB := hasDerivAt_cos_sq_sub_sin_sq_phase y
  have hU : HasDerivAt (fun _ : ℝ => Real.sin (2 * Real.pi * x) ^ 2) 0 y :=
    hasDerivAt_const y _
  have hD := hasDerivAt_b1A2LocalDenominator_y μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h₁ := ((hB.mul hU).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (-2 * (2 * Real.pi) ^ 2)
  have h₂ := ((((hs.pow 2).mul (hc.pow 2)).mul hU).div (hD.pow 3)
    (pow_ne_zero 3 hD0)).const_mul (8 * (2 * Real.pi) ^ 2)
  have h := h₁.add h₂
  unfold b1A2LocalRieszRealDyy b1A2LocalRieszRealDyyy
  convert h using 1 <;> try rfl
  case e'_9 =>
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
    field_simp [hD0]
    ring

lemma hasDerivAt_b1A2LocalRieszRealDxxy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDxx μ x t)
      (b1A2LocalRieszRealDxxy μ x y) y := by
  have hs := hasDerivAt_sin_phase_angle y
  have hB : HasDerivAt
      (fun _ : ℝ => Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2)
      0 y := hasDerivAt_const y _
  have hN := (hs.pow 2).const_add μ
  have hU : HasDerivAt
      (fun _ : ℝ => Real.sin (2 * Real.pi * x) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2)
      0 y := hasDerivAt_const y _
  have hD := hasDerivAt_b1A2LocalDenominator_y μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h₁ := ((hB.mul hN).div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (2 * (2 * Real.pi) ^ 2)
  have h₂ := ((hU.mul hN).div (hD.pow 3) (pow_ne_zero 3 hD0)).const_mul
    (-8 * (2 * Real.pi) ^ 2)
  have h := h₁.add h₂
  unfold b1A2LocalRieszRealDxx b1A2LocalRieszRealDxxy
  convert h using 1 <;> try rfl
  case e'_8 =>
    funext t
    simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
    field_simp [hD0]
    ring

lemma hasDerivAt_b1A2LocalRieszRealDxyy {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => b1A2LocalRieszRealDyy μ t y)
      (b1A2LocalRieszRealDxyy μ x y) x := by
  have hs := hasDerivAt_sin_phase_angle x
  have hB : HasDerivAt
      (fun _ : ℝ => Real.cos (2 * Real.pi * y) ^ 2 - Real.sin (2 * Real.pi * y) ^ 2)
      0 x := hasDerivAt_const x _
  have hQ : HasDerivAt
      (fun _ : ℝ => Real.sin (2 * Real.pi * y) ^ 2 * Real.cos (2 * Real.pi * y) ^ 2)
      0 x := hasDerivAt_const x _
  have hB' := hB.mul (hs.pow 2)
  have hU := hQ.mul (hs.pow 2)
  have hD := hasDerivAt_b1A2LocalDenominator_x μ x y
  have hD0 := (b1A2LocalDenominator_pos hμ x y).ne'
  have h₁ := (hB'.div (hD.pow 2) (pow_ne_zero 2 hD0)).const_mul
    (-2 * (2 * Real.pi) ^ 2)
  have h₂ := (hU.div (hD.pow 3) (pow_ne_zero 3 hD0)).const_mul
    (8 * (2 * Real.pi) ^ 2)
  have h := h₁.add h₂
  unfold b1A2LocalRieszRealDyy b1A2LocalRieszRealDxyy
  convert h using 1 <;> try rfl
  case e'_9 =>
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub] at h ⊢
    field_simp [hD0]
    ring

lemma partialX_b1A2LocalRieszDxx {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRieszDxx μ) = b1A2LocalRieszDxxx μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ, ← partialX_b1A2LocalRiesz hμ]
    exact (contDiff_partialX (contDiff_partialX
      (contDiff_b1A2LocalRiesz hμ))).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxxx hμ x y).ofReal_comp.deriv

lemma partialY_b1A2LocalRieszDyy {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LocalRieszDyy μ) = b1A2LocalRieszDyyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ, ← partialY_b1A2LocalRiesz hμ]
    exact (contDiff_partialY (contDiff_partialY
      (contDiff_b1A2LocalRiesz hμ))).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDyyy hμ x y).ofReal_comp.deriv

lemma partialY_b1A2LocalRieszDxx {μ : ℝ} (hμ : 0 < μ) :
    partialY (b1A2LocalRieszDxx μ) = b1A2LocalRieszDxxy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ, ← partialX_b1A2LocalRiesz hμ]
    exact (contDiff_partialX (contDiff_partialX
      (contDiff_b1A2LocalRiesz hμ))).differentiable (by simp)
  rw [partialY_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxxy hμ x y).ofReal_comp.deriv

lemma partialX_b1A2LocalRieszDyy {μ : ℝ} (hμ : 0 < μ) :
    partialX (b1A2LocalRieszDyy μ) = b1A2LocalRieszDxyy μ := by
  funext x y
  have hd : Differentiable ℝ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ, ← partialY_b1A2LocalRiesz hμ]
    exact (contDiff_partialY (contDiff_partialY
      (contDiff_b1A2LocalRiesz hμ))).differentiable (by simp)
  rw [partialX_eq_deriv hd]
  exact (hasDerivAt_b1A2LocalRieszRealDxyy hμ x y).ofReal_comp.deriv

/-- The four third partials of the complex local Riesz factor are exactly the
computed derivatives. -/
theorem b1A2LocalRiesz_third_derivatives {μ : ℝ} (hμ : 0 < μ) :
    partialX (partialX (partialX (b1A2LocalRiesz μ))) = b1A2LocalRieszDxxx μ ∧
    partialY (partialY (partialY (b1A2LocalRiesz μ))) = b1A2LocalRieszDyyy μ ∧
    partialY (partialX (partialX (b1A2LocalRiesz μ))) = b1A2LocalRieszDxxy μ ∧
    partialX (partialY (partialY (b1A2LocalRiesz μ))) = b1A2LocalRieszDxyy μ := by
  rw [partialX_b1A2LocalRiesz hμ, partialX_b1A2LocalRieszDx hμ,
    partialX_b1A2LocalRieszDxx hμ, partialY_b1A2LocalRiesz hμ,
    partialY_b1A2LocalRieszDy hμ, partialY_b1A2LocalRieszDyy hμ,
    partialY_b1A2LocalRieszDxx hμ, partialX_b1A2LocalRieszDyy hμ]
  exact ⟨rfl, rfl, rfl, rfl⟩


private lemma two_sqrt_quadratic_le_sqrt_denominator {q D : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D) :
    2 * Real.sqrt q ≤ Real.sqrt D := by
  by_contra hn
  have hlt : Real.sqrt D < 2 * Real.sqrt q := lt_of_not_ge hn
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg D) hlt
  have hq2 := Real.sq_sqrt hq
  have hD2 := Real.sq_sqrt hD.le
  nlinarith

private lemma cubic_radius_div_sqrt {q D : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D) :
    (Real.sqrt q) ^ 3 / Real.sqrt D ≤ (Real.sqrt q) ^ 2 / 2 := by
  have hr := two_sqrt_quadratic_le_sqrt_denominator hq hD hqD
  have hs := Real.sqrt_pos.2 hD
  have hr0 := Real.sqrt_nonneg q
  have hf : Real.sqrt q / Real.sqrt D ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hs]
    linarith
  calc
    (Real.sqrt q) ^ 3 / Real.sqrt D =
        (Real.sqrt q) ^ 2 * (Real.sqrt q / Real.sqrt D) := by ring
    _ ≤ (Real.sqrt q) ^ 2 * (1 / 2 : ℝ) := by gcongr
    _ = (Real.sqrt q) ^ 2 / 2 := by ring

private lemma cubic_radius_div_sqrt_cube {q D : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D) :
    (Real.sqrt q) ^ 3 / (Real.sqrt D) ^ 3 ≤ (1 / 8 : ℝ) := by
  have hr := two_sqrt_quadratic_le_sqrt_denominator hq hD hqD
  have hs := Real.sqrt_pos.2 hD
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt q) hr 3
  rw [div_le_iff₀ (pow_pos hs 3)]
  nlinarith

private lemma cubic_abs_div_sq_of_sqrt_mul {q D a : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D)
    (ha : |a| ≤ Real.sqrt D * D) :
    (Real.sqrt q) ^ 3 * |a / D ^ 2| ≤ (Real.sqrt q) ^ 2 / 2 := by
  have hs := Real.sqrt_pos.2 hD
  have hDs : D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD.le).symm
  have hquot : |a / D ^ 2| ≤ 1 / Real.sqrt D := by
    rw [abs_div, abs_pow, abs_of_pos hD]
    calc
      |a| / D ^ 2 ≤ (Real.sqrt D * D) / D ^ 2 :=
        div_le_div_of_nonneg_right ha (sq_nonneg D)
      _ = 1 / Real.sqrt D := by field_simp [hD.ne', hs.ne']; nlinarith [Real.sq_sqrt hD.le]
  calc
    _ ≤ (Real.sqrt q) ^ 3 * (1 / Real.sqrt D) := by gcongr
    _ = (Real.sqrt q) ^ 3 / Real.sqrt D := by ring
    _ ≤ _ := cubic_radius_div_sqrt hq hD hqD

private lemma cubic_abs_div_sq_of_sqrt {q D a : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D)
    (ha : |a| ≤ Real.sqrt D) :
    (Real.sqrt q) ^ 3 * |a / D ^ 2| ≤ (1 / 8 : ℝ) := by
  have hs := Real.sqrt_pos.2 hD
  have hDs : D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD.le).symm
  have hquot : |a / D ^ 2| ≤ 1 / (Real.sqrt D) ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos hD]
    calc
      |a| / D ^ 2 ≤ Real.sqrt D / D ^ 2 :=
        div_le_div_of_nonneg_right ha (sq_nonneg D)
      _ = 1 / (Real.sqrt D) ^ 3 := by field_simp [hD.ne', hs.ne']; nlinarith [Real.sq_sqrt hD.le]
  calc
    _ ≤ (Real.sqrt q) ^ 3 * (1 / (Real.sqrt D) ^ 3) := by gcongr
    _ = (Real.sqrt q) ^ 3 / (Real.sqrt D) ^ 3 := by ring
    _ ≤ _ := cubic_radius_div_sqrt_cube hq hD hqD

private lemma cubic_abs_div_cube_of_sqrt_mul {q D a : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D)
    (ha : |a| ≤ Real.sqrt D * D) :
    (Real.sqrt q) ^ 3 * |a / D ^ 3| ≤ (1 / 8 : ℝ) := by
  have hs := Real.sqrt_pos.2 hD
  have hDs : D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD.le).symm
  have hquot : |a / D ^ 3| ≤ 1 / (Real.sqrt D) ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos hD]
    calc
      |a| / D ^ 3 ≤ (Real.sqrt D * D) / D ^ 3 :=
        div_le_div_of_nonneg_right ha (by positivity)
      _ = 1 / (Real.sqrt D) ^ 3 := by field_simp [hD.ne', hs.ne']; nlinarith [Real.sq_sqrt hD.le]
  calc
    _ ≤ (Real.sqrt q) ^ 3 * (1 / (Real.sqrt D) ^ 3) := by gcongr
    _ = (Real.sqrt q) ^ 3 / (Real.sqrt D) ^ 3 := by ring
    _ ≤ _ := cubic_radius_div_sqrt_cube hq hD hqD

private lemma cubic_abs_div_fourth_of_sqrt_mul_sq {q D a : ℝ}
    (hq : 0 ≤ q) (hD : 0 < D) (hqD : 4 * q ≤ D)
    (ha : |a| ≤ Real.sqrt D * D ^ 2) :
    (Real.sqrt q) ^ 3 * |a / D ^ 4| ≤ (1 / 8 : ℝ) := by
  have hs := Real.sqrt_pos.2 hD
  have hDs : D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD.le).symm
  have hquot : |a / D ^ 4| ≤ 1 / (Real.sqrt D) ^ 3 := by
    rw [abs_div, abs_pow, abs_of_pos hD]
    calc
      |a| / D ^ 4 ≤ (Real.sqrt D * D ^ 2) / D ^ 4 :=
        div_le_div_of_nonneg_right ha (by positivity)
      _ = 1 / (Real.sqrt D) ^ 3 := by field_simp [hD.ne', hs.ne']; nlinarith [Real.sq_sqrt hD.le]
  calc
    _ ≤ (Real.sqrt q) ^ 3 * (1 / (Real.sqrt D) ^ 3) := by gcongr
    _ = (Real.sqrt q) ^ 3 / (Real.sqrt D) ^ 3 := by ring
    _ ≤ _ := cubic_radius_div_sqrt_cube hq hD hqD


private lemma abs_sin_x_le_sqrt_denominator {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |Real.sin (2 * Real.pi * x)| ≤ Real.sqrt (b1A2LocalDenominator μ x y) := by
  apply (Real.le_sqrt (abs_nonneg _)
    (b1A2LocalDenominator_pos hμ x y).le).2
  rw [sq_abs]
  exact b1A2LocalDenominator_ge_sine_sq hμ x y

private lemma abs_sin_y_le_sqrt_denominator {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |Real.sin (2 * Real.pi * y)| ≤ Real.sqrt (b1A2LocalDenominator μ x y) := by
  apply (Real.le_sqrt (abs_nonneg _)
    (b1A2LocalDenominator_pos hμ x y).le).2
  rw [sq_abs]
  exact b1A2LocalDenominator_ge_sine_y_sq hμ x y

/-- The cubic angular estimate for the third pure-`x` derivative, with only
an elementary lower bound on the local denominator. -/
theorem cubic_mul_norm_b1A2LocalRieszDxxx_le_of_denominator
    {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hq : 0 ≤ x ^ 2 + y ^ 2) (hq1 : x ^ 2 + y ^ 2 ≤ 1)
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxxx μ x y‖ ≤
      13 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let N := μ + Real.sin (2 * Real.pi * y) ^ 2
  let B := c ^ 2 - s ^ 2
  let D := b1A2LocalDenominator μ x y
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let sd := Real.sqrt D
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hs : |s| ≤ sd := abs_sin_x_le_sqrt_denominator hμ x y
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hp : 0 < p := by dsimp [p]; positivity
  have hsd : 0 ≤ sd := Real.sqrt_nonneg D
  have hDs : sd ^ 2 = D := Real.sq_sqrt hDp.le
  have ha1 : |s * c * N| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |s| * |c| * N ≤ sd * 1 * D := by gcongr
      _ = sd * D := by ring
  have ha2 : |s * c * B * N| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |s| * |c| * |B| * N ≤ sd * 1 * 1 * D := by gcongr
      _ = sd * D := by ring
  have ha3 : |s ^ 3 * c ^ 3 * N| ≤ sd * D ^ 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hN0]
    have hs3 := pow_le_pow_left₀ (abs_nonneg s) hs 3
    have hc3 := pow_le_pow_left₀ (abs_nonneg c) hc 3
    calc
      |s| ^ 3 * |c| ^ 3 * N ≤ sd ^ 3 * 1 ^ 3 * D := by gcongr
      _ = sd * (sd ^ 2) * D := by ring
      _ = sd * D ^ 2 := by rw [hDs]; ring
  have h1 := cubic_abs_div_sq_of_sqrt_mul hq hDp hD ha1
  have h2 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha2
  have h3 := cubic_abs_div_fourth_of_sqrt_mul_sq hq hDp hD ha3
  change r ^ 3 * ‖b1A2LocalRieszDxxx μ x y‖ ≤ 13 * p ^ 3
  rw [b1A2LocalRieszDxxx, Complex.norm_real, Real.norm_eq_abs]
  change r ^ 3 * |-8 * p ^ 3 * (s * c * N / D ^ 2) -
    24 * p ^ 3 * (s * c * B * N / D ^ 3) +
    48 * p ^ 3 * (s ^ 3 * c ^ 3 * N / D ^ 4)| ≤ 13 * p ^ 3
  have htri : r ^ 3 * |-8 * p ^ 3 * (s * c * N / D ^ 2) -
      24 * p ^ 3 * (s * c * B * N / D ^ 3) +
      48 * p ^ 3 * (s ^ 3 * c ^ 3 * N / D ^ 4)| ≤
      8 * p ^ 3 * (r ^ 3 * |s * c * N / D ^ 2|) +
      24 * p ^ 3 * (r ^ 3 * |s * c * B * N / D ^ 3|) +
      48 * p ^ 3 * (r ^ 3 * |s ^ 3 * c ^ 3 * N / D ^ 4|) := by
    calc
      _ ≤ r ^ 3 * (|-8 * p ^ 3 * (s * c * N / D ^ 2)| +
          |24 * p ^ 3 * (s * c * B * N / D ^ 3)| +
          |48 * p ^ 3 * (s ^ 3 * c ^ 3 * N / D ^ 4)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (abs_add_le _ _).trans
          (add_le_add (abs_sub_le_add_abs _ _) le_rfl)
      _ = _ := by
        simp only [abs_mul, abs_neg,
          abs_of_pos (by positivity : 0 < p ^ 3),
                    abs_of_pos (by positivity : 0 < 24 * p ^ 3),
          abs_of_pos (by positivity : 0 < 48 * p ^ 3)]
        ring
  calc
    _ ≤ _ := htri
    _ ≤ 8 * p ^ 3 * (r ^ 2 / 2) + 24 * p ^ 3 * (1 / 8 : ℝ) +
        48 * p ^ 3 * (1 / 8 : ℝ) := by gcongr
    _ = p ^ 3 * (4 * r ^ 2 + 9) := by ring
    _ ≤ p ^ 3 * 13 := by
      have hr2 : r ^ 2 ≤ 1 := by
        dsimp [r]
        rwa [Real.sq_sqrt hq]
      have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith [pow_nonneg hp.le 3]
    _ = _ := by ring


/-- The coordinate-swapped cubic estimate for the third pure-`y` derivative. -/
theorem cubic_mul_norm_b1A2LocalRieszDyyy_le_of_denominator
    {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hq : 0 ≤ x ^ 2 + y ^ 2) (hq1 : x ^ 2 + y ^ 2 ≤ 1)
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDyyy μ x y‖ ≤
      13 * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let U := s ^ 2
  let B := z ^ 2 - t ^ 2
  let D := b1A2LocalDenominator μ x y
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let sd := Real.sqrt D
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hU0 : 0 ≤ U := sq_nonneg s
  have hUD : U ≤ D := b1A2LocalDenominator_ge_sine_sq hμ x y
  have ht : |t| ≤ sd := abs_sin_y_le_sqrt_denominator hμ x y
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hp : 0 < p := by dsimp [p]; positivity
  have hsd : 0 ≤ sd := Real.sqrt_nonneg D
  have hDs : sd ^ 2 = D := Real.sq_sqrt hDp.le
  have ha1 : |t * z * U| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |t| * |z| * U ≤ sd * 1 * D := by gcongr
      _ = sd * D := by ring
  have ha2 : |t * z * B * U| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |t| * |z| * |B| * U ≤ sd * 1 * 1 * D := by gcongr
      _ = sd * D := by ring
  have ha3 : |t ^ 3 * z ^ 3 * U| ≤ sd * D ^ 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hU0]
    have ht3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
    have hz3 := pow_le_pow_left₀ (abs_nonneg z) hz 3
    calc
      |t| ^ 3 * |z| ^ 3 * U ≤ sd ^ 3 * 1 ^ 3 * D := by gcongr
      _ = sd * (sd ^ 2) * D := by ring
      _ = sd * D ^ 2 := by rw [hDs]; ring
  have h1 := cubic_abs_div_sq_of_sqrt_mul hq hDp hD ha1
  have h2 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha2
  have h3 := cubic_abs_div_fourth_of_sqrt_mul_sq hq hDp hD ha3
  change r ^ 3 * ‖b1A2LocalRieszDyyy μ x y‖ ≤ 13 * p ^ 3
  rw [b1A2LocalRieszDyyy, Complex.norm_real, Real.norm_eq_abs]
  change r ^ 3 * |8 * p ^ 3 * (t * z * U / D ^ 2) +
    24 * p ^ 3 * (t * z * B * U / D ^ 3) -
    48 * p ^ 3 * (t ^ 3 * z ^ 3 * U / D ^ 4)| ≤ 13 * p ^ 3
  have htri : r ^ 3 * |8 * p ^ 3 * (t * z * U / D ^ 2) +
      24 * p ^ 3 * (t * z * B * U / D ^ 3) -
      48 * p ^ 3 * (t ^ 3 * z ^ 3 * U / D ^ 4)| ≤
      8 * p ^ 3 * (r ^ 3 * |t * z * U / D ^ 2|) +
      24 * p ^ 3 * (r ^ 3 * |t * z * B * U / D ^ 3|) +
      48 * p ^ 3 * (r ^ 3 * |t ^ 3 * z ^ 3 * U / D ^ 4|) := by
    calc
      _ ≤ r ^ 3 * (|8 * p ^ 3 * (t * z * U / D ^ 2)| +
          |24 * p ^ 3 * (t * z * B * U / D ^ 3)| +
          |48 * p ^ 3 * (t ^ 3 * z ^ 3 * U / D ^ 4)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (abs_sub_le_add_abs _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by
        simp only [abs_mul,
          abs_of_pos (by positivity : 0 < p ^ 3),
          abs_of_pos (by positivity : 0 < 24 * p ^ 3),
          abs_of_pos (by positivity : 0 < 48 * p ^ 3)]
        ring
  calc
    _ ≤ _ := htri
    _ ≤ 8 * p ^ 3 * (r ^ 2 / 2) + 24 * p ^ 3 * (1 / 8 : ℝ) +
        48 * p ^ 3 * (1 / 8 : ℝ) := by gcongr
    _ = p ^ 3 * (4 * r ^ 2 + 9) := by ring
    _ ≤ p ^ 3 * 13 := by
      have hr2 : r ^ 2 ≤ 1 := by
        dsimp [r]
        rwa [Real.sq_sqrt hq]
      have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith [pow_nonneg hp.le 3]
    _ = _ := by ring


private lemma abs_sum4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ (|a + b| + |c|) + |d| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|a| + |b|) + |c|) + |d| := by gcongr; exact abs_add_le _ _

/-- Cubic angular estimate for two `x` derivatives followed by one `y`
derivative. -/
theorem cubic_mul_norm_b1A2LocalRieszDxxy_le_of_denominator
    {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hq : 0 ≤ x ^ 2 + y ^ 2)
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxxy μ x y‖ ≤
      (19 / 2 : ℝ) * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let B := c ^ 2 - s ^ 2
  let N := μ + t ^ 2
  let D := b1A2LocalDenominator μ x y
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let sd := Real.sqrt D
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hND : N ≤ D := b1A2LocalDenominator_ge_transverse hμ x y
  have hs : |s| ≤ sd := abs_sin_x_le_sqrt_denominator hμ x y
  have ht : |t| ≤ sd := abs_sin_y_le_sqrt_denominator hμ x y
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have hs2 : |s| ^ 2 ≤ D := by
    rw [sq_abs]
    exact b1A2LocalDenominator_ge_sine_sq hμ x y
  have hc2 : |c| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hsd : 0 ≤ sd := Real.sqrt_nonneg D
  have ha1 : |B * t * z| ≤ sd := by
    simp only [abs_mul]
    calc
      |B| * |t| * |z| ≤ 1 * sd * 1 := by gcongr
      _ = sd := by ring
  have ha2 : |B * N * t * z| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hN0]
    calc
      |B| * N * |t| * |z| ≤ 1 * D * sd * 1 := by gcongr
      _ = sd * D := by ring
  have ha3 : |s ^ 2 * c ^ 2 * t * z| ≤ sd * D := by
    simp only [abs_mul, abs_pow]
    calc
      |s| ^ 2 * |c| ^ 2 * |t| * |z| ≤ D * 1 ^ 2 * sd * 1 := by gcongr
      _ = sd * D := by ring
  have ha4 : |s ^ 2 * c ^ 2 * N * t * z| ≤ sd * D ^ 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hN0]
    calc
      |s| ^ 2 * |c| ^ 2 * N * |t| * |z| ≤ D * 1 ^ 2 * D * sd * 1 := by gcongr
      _ = sd * D ^ 2 := by ring
  have h1 := cubic_abs_div_sq_of_sqrt hq hDp hD ha1
  have h2 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha2
  have h3 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha3
  have h4 := cubic_abs_div_fourth_of_sqrt_mul_sq hq hDp hD ha4
  change r ^ 3 * ‖b1A2LocalRieszDxxy μ x y‖ ≤ (19 / 2 : ℝ) * p ^ 3
  rw [b1A2LocalRieszDxxy, Complex.norm_real, Real.norm_eq_abs]
  change r ^ 3 * |4 * p ^ 3 * (B * t * z / D ^ 2) -
    8 * p ^ 3 * (B * N * t * z / D ^ 3) -
    16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3) +
    48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| ≤ (19 / 2 : ℝ) * p ^ 3
  have htri : r ^ 3 * |4 * p ^ 3 * (B * t * z / D ^ 2) -
      8 * p ^ 3 * (B * N * t * z / D ^ 3) -
      16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3) +
      48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| ≤
      4 * p ^ 3 * (r ^ 3 * |B * t * z / D ^ 2|) +
      8 * p ^ 3 * (r ^ 3 * |B * N * t * z / D ^ 3|) +
      16 * p ^ 3 * (r ^ 3 * |s ^ 2 * c ^ 2 * t * z / D ^ 3|) +
      48 * p ^ 3 * (r ^ 3 * |s ^ 2 * c ^ 2 * N * t * z / D ^ 4|) := by
    calc
      _ = r ^ 3 * |4 * p ^ 3 * (B * t * z / D ^ 2) +
          (-8 * p ^ 3 * (B * N * t * z / D ^ 3)) +
          (-16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3)) +
          48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)| := by ring_nf
      _ ≤ r ^ 3 * (|4 * p ^ 3 * (B * t * z / D ^ 2)| +
          |-8 * p ^ 3 * (B * N * t * z / D ^ 3)| +
          |-16 * p ^ 3 * (s ^ 2 * c ^ 2 * t * z / D ^ 3)| +
          |48 * p ^ 3 * (s ^ 2 * c ^ 2 * N * t * z / D ^ 4)|) := by
        gcongr
        exact abs_sum4_le _ _ _ _
      _ = _ := by
        simp only [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < p ^ 3)]
        ring
  calc
    _ ≤ _ := htri
    _ ≤ 4 * p ^ 3 * (1 / 8 : ℝ) + 8 * p ^ 3 * (1 / 8 : ℝ) +
        16 * p ^ 3 * (1 / 8 : ℝ) + 48 * p ^ 3 * (1 / 8 : ℝ) := by gcongr
    _ = _ := by ring

/-- Cubic angular estimate for one `x` derivative followed by two `y`
derivatives. -/
theorem cubic_mul_norm_b1A2LocalRieszDxyy_le_of_denominator
    {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hq : 0 ≤ x ^ 2 + y ^ 2)
    (hD : 4 * (x ^ 2 + y ^ 2) ≤ b1A2LocalDenominator μ x y) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxyy μ x y‖ ≤
      (19 / 2 : ℝ) * (2 * Real.pi) ^ 3 := by
  let p := 2 * Real.pi
  let s := Real.sin (2 * Real.pi * x)
  let c := Real.cos (2 * Real.pi * x)
  let t := Real.sin (2 * Real.pi * y)
  let z := Real.cos (2 * Real.pi * y)
  let U := s ^ 2
  let B := z ^ 2 - t ^ 2
  let D := b1A2LocalDenominator μ x y
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  let sd := Real.sqrt D
  have hDp : 0 < D := b1A2LocalDenominator_pos hμ x y
  have hU0 : 0 ≤ U := sq_nonneg s
  have hUD : U ≤ D := b1A2LocalDenominator_ge_sine_sq hμ x y
  have hs : |s| ≤ sd := abs_sin_x_le_sqrt_denominator hμ x y
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hz : |z| ≤ 1 := Real.abs_cos_le_one _
  have hB : |B| ≤ 1 := abs_cos_sq_sub_sin_sq_le_one _
  have ht2 : |t| ^ 2 ≤ D := by
    rw [sq_abs]
    exact b1A2LocalDenominator_ge_sine_y_sq hμ x y
  have hz2 : |z| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hsd : 0 ≤ sd := Real.sqrt_nonneg D
  have ha1 : |B * s * c| ≤ sd := by
    simp only [abs_mul]
    calc
      |B| * |s| * |c| ≤ 1 * sd * 1 := by gcongr
      _ = sd := by ring
  have ha2 : |B * U * s * c| ≤ sd * D := by
    simp only [abs_mul, abs_of_nonneg hU0]
    calc
      |B| * U * |s| * |c| ≤ 1 * D * sd * 1 := by gcongr
      _ = sd * D := by ring
  have ha3 : |t ^ 2 * z ^ 2 * s * c| ≤ sd * D := by
    simp only [abs_mul, abs_pow]
    calc
      |t| ^ 2 * |z| ^ 2 * |s| * |c| ≤ D * 1 ^ 2 * sd * 1 := by gcongr
      _ = sd * D := by ring
  have ha4 : |t ^ 2 * z ^ 2 * U * s * c| ≤ sd * D ^ 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hU0]
    calc
      |t| ^ 2 * |z| ^ 2 * U * |s| * |c| ≤ D * 1 ^ 2 * D * sd * 1 := by gcongr
      _ = sd * D ^ 2 := by ring
  have h1 := cubic_abs_div_sq_of_sqrt hq hDp hD ha1
  have h2 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha2
  have h3 := cubic_abs_div_cube_of_sqrt_mul hq hDp hD ha3
  have h4 := cubic_abs_div_fourth_of_sqrt_mul_sq hq hDp hD ha4
  change r ^ 3 * ‖b1A2LocalRieszDxyy μ x y‖ ≤ (19 / 2 : ℝ) * p ^ 3
  rw [b1A2LocalRieszDxyy, Complex.norm_real, Real.norm_eq_abs]
  change r ^ 3 * |-4 * p ^ 3 * (B * s * c / D ^ 2) +
    8 * p ^ 3 * (B * U * s * c / D ^ 3) +
    16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3) -
    48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4)| ≤ (19 / 2 : ℝ) * p ^ 3
  have htri : r ^ 3 * |-4 * p ^ 3 * (B * s * c / D ^ 2) +
      8 * p ^ 3 * (B * U * s * c / D ^ 3) +
      16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3) -
      48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4)| ≤
      4 * p ^ 3 * (r ^ 3 * |B * s * c / D ^ 2|) +
      8 * p ^ 3 * (r ^ 3 * |B * U * s * c / D ^ 3|) +
      16 * p ^ 3 * (r ^ 3 * |t ^ 2 * z ^ 2 * s * c / D ^ 3|) +
      48 * p ^ 3 * (r ^ 3 * |t ^ 2 * z ^ 2 * U * s * c / D ^ 4|) := by
    calc
      _ ≤ r ^ 3 * (|-4 * p ^ 3 * (B * s * c / D ^ 2)| +
          |8 * p ^ 3 * (B * U * s * c / D ^ 3)| +
          |16 * p ^ 3 * (t ^ 2 * z ^ 2 * s * c / D ^ 3)| +
          |48 * p ^ 3 * (t ^ 2 * z ^ 2 * U * s * c / D ^ 4)|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (abs_sub_le_add_abs _ _).trans
          (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ = _ := by
        simp only [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < p ^ 3)]
        ring
  calc
    _ ≤ _ := htri
    _ ≤ 4 * p ^ 3 * (1 / 8 : ℝ) + 8 * p ^ 3 * (1 / 8 : ℝ) +
        16 * p ^ 3 * (1 / 8 : ℝ) + 48 * p ^ 3 * (1 / 8 : ℝ) := by gcongr
    _ = _ := by ring


private lemma partialX_two_of_contDiff {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialX (fun x y => 2 * f x y) = fun x y => 2 * partialX f x y := by
  have hc : partialX (fun _ _ : ℝ => (2 : ℂ)) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => (2 : ℂ)) (x, y)) (1, 0) = 0
    simp
  rw [partialX_mul_high contDiff_const hf, hc]
  funext x y
  simp

private lemma partialY_two_of_contDiff {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    partialY (fun x y => 2 * f x y) = fun x y => 2 * partialY f x y := by
  have hc : partialY (fun _ _ : ℝ => (2 : ℂ)) = fun _ _ => 0 := by
    funext x y
    change (fderiv ℝ (fun _ : ℝ × ℝ => (2 : ℂ)) (x, y)) (0, 1) = 0
    simp
  rw [partialY_mul_high contDiff_const hf, hc]
  funext x y
  simp

/-- On the tight cutoff core, all third derivatives of the literal zero model
are exactly twice the computed local Riesz derivatives. -/
theorem b1A2LowModelZero_third_derivatives_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    partialX (partialX (partialX (b1A2LowModelZero μ))) x y =
      2 * b1A2LocalRieszDxxx μ x y ∧
    partialY (partialY (partialY (b1A2LowModelZero μ))) x y =
      2 * b1A2LocalRieszDyyy μ x y ∧
    partialY (partialX (partialX (b1A2LowModelZero μ))) x y =
      2 * b1A2LocalRieszDxxy μ x y ∧
    partialX (partialY (partialY (b1A2LowModelZero μ))) x y =
      2 * b1A2LocalRieszDxyy μ x y := by
  have hR := contDiff_b1A2LocalRiesz hμ
  have hopen : IsOpen {p : ℝ × ℝ | b1A2LowCutoffRho p.1 p.2 < (1 / 16 : ℝ)} :=
    isOpen_lt contDiff_b1A2LowCutoffRho.continuous continuous_const
  have heq (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (b1A2LowModelZero μ) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRiesz μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    change b1A2LowCutoff p.1 p.2 * (2 * b1A2LocalRiesz μ p.1 p.2) =
      2 * b1A2LocalRiesz μ p.1 p.2
    rw [b1A2LowCutoff, b1A2LowCutoffReal_eq_one hp.le]
    simp
  have hxev (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (partialX (b1A2LowModelZero μ)) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRieszDx μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    have h := partialX_congr_phase (heq p.1 p.2 hp)
    rw [partialX_two_of_contDiff hR, partialX_b1A2LocalRiesz hμ] at h
    exact h
  have hyev (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (partialY (b1A2LowModelZero μ)) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRieszDy μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    have h := partialY_congr_phase (heq p.1 p.2 hp)
    rw [partialY_two_of_contDiff hR, partialY_b1A2LocalRiesz hμ] at h
    exact h
  have hRx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDx μ)) := by
    rw [← partialX_b1A2LocalRiesz hμ]
    exact contDiff_partialX hR
  have hRy : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDy μ)) := by
    rw [← partialY_b1A2LocalRiesz hμ]
    exact contDiff_partialY hR
  have hxxev (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (partialX (partialX (b1A2LowModelZero μ))) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRieszDxx μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    have h := partialX_congr_phase (hxev p.1 p.2 hp)
    rw [partialX_two_of_contDiff hRx, partialX_b1A2LocalRieszDx hμ] at h
    exact h
  have hyyev (u v : ℝ) (hu : b1A2LowCutoffRho u v < (1 / 16 : ℝ)) :
      Function.uncurry (partialY (partialY (b1A2LowModelZero μ))) =ᶠ[𝓝 (u, v)]
        Function.uncurry (fun x y => 2 * b1A2LocalRieszDyy μ x y) := by
    filter_upwards [hopen.mem_nhds hu] with p hp
    have h := partialY_congr_phase (hyev p.1 p.2 hp)
    rw [partialY_two_of_contDiff hRy, partialY_b1A2LocalRieszDy hμ] at h
    exact h
  have hRxx : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDxx μ)) := by
    rw [← partialX_b1A2LocalRieszDx hμ]
    exact contDiff_partialX hRx
  have hRyy : ContDiff ℝ ∞ (Function.uncurry (b1A2LocalRieszDyy μ)) := by
    rw [← partialY_b1A2LocalRieszDy hμ]
    exact contDiff_partialY hRy
  have hxxx := partialX_congr_phase (hxxev x y hρ)
  rw [partialX_two_of_contDiff hRxx, partialX_b1A2LocalRieszDxx hμ] at hxxx
  have hyyy := partialY_congr_phase (hyyev x y hρ)
  rw [partialY_two_of_contDiff hRyy, partialY_b1A2LocalRieszDyy hμ] at hyyy
  have hxxy := partialY_congr_phase (hxxev x y hρ)
  rw [partialY_two_of_contDiff hRxx, partialY_b1A2LocalRieszDxx hμ] at hxxy
  have hxyy := partialX_congr_phase (hyyev x y hρ)
  rw [partialX_two_of_contDiff hRyy, partialX_b1A2LocalRieszDyy hμ] at hxyy
  exact ⟨hxxx, hyyy, hxxy, hxyy⟩

/-- Mass-independent third-order angular bounds for the literal zero model on
its full tight-cutoff core. -/
theorem b1A2LowModelZero_cubic_angular_core {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2 : ℝ)) (hy : |y| ≤ (1 / 2 : ℝ))
    (hρ : b1A2LowCutoffRho x y < (1 / 16 : ℝ)) :
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialX (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      26 * (2 * Real.pi) ^ 3 ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialY (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      26 * (2 * Real.pi) ^ 3 ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialY (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤
      19 * (2 * Real.pi) ^ 3 ∧
    (Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 *
        ‖partialX (partialY (partialY (b1A2LowModelZero μ))) x y‖ ≤
      19 * (2 * Real.pi) ^ 3 := by
  have hq : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hx2 : x ^ 2 ≤ (1 / 4 : ℝ) := by
    have hp : 0 ≤ (1 / 2 - |x|) * (1 / 2 + |x|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs x]
  have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) := by
    have hp : 0 ≤ (1 / 2 - |y|) * (1 / 2 + |y|) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [sq_abs y]
  have hq1 : x ^ 2 + y ^ 2 ≤ 1 := by linarith
  have hD := b1A2LocalDenominator_core_lower hμ hx hy hρ
  obtain ⟨hxd, hyd, hxyd, hyyd⟩ := b1A2LowModelZero_third_derivatives_core hμ hρ
  have hxx := cubic_mul_norm_b1A2LocalRieszDxxx_le_of_denominator hμ hq hq1 hD
  have hyy := cubic_mul_norm_b1A2LocalRieszDyyy_le_of_denominator hμ hq hq1 hD
  have hxxy := cubic_mul_norm_b1A2LocalRieszDxxy_le_of_denominator hμ hq hD
  have hyyx := cubic_mul_norm_b1A2LocalRieszDxyy_le_of_denominator hμ hq hD
  rw [hxd, hyd, hxyd, hyyd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = 2 * ((Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxxx μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * (13 * (2 * Real.pi) ^ 3) := mul_le_mul_of_nonneg_left hxx (by norm_num)
      _ = _ := by ring
  · calc
      _ = 2 * ((Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDyyy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * (13 * (2 * Real.pi) ^ 3) := mul_le_mul_of_nonneg_left hyy (by norm_num)
      _ = _ := by ring
  · calc
      _ = 2 * ((Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxxy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * ((19 / 2 : ℝ) * (2 * Real.pi) ^ 3) :=
        mul_le_mul_of_nonneg_left hxxy (by norm_num)
      _ = _ := by ring
  · calc
      _ = 2 * ((Real.sqrt (x ^ 2 + y ^ 2)) ^ 3 * ‖b1A2LocalRieszDxyy μ x y‖) := by
        simp only [norm_mul, norm_ofNat]
        ring
      _ ≤ 2 * ((19 / 2 : ℝ) * (2 * Real.pi) ^ 3) :=
        mul_le_mul_of_nonneg_left hyyx (by norm_num)
      _ = _ := by ring


/-- Exact oscillatory formula for the literal periodic Fourier kernel under
three outer integrations by parts.  This is an identity, not a claimed decay
estimate for the third-derivative coefficient. -/
theorem periodicKernel2_b1A2LowModelZero_third_outer {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 (b1A2LowModelZero μ) n =
      periodicKernel2 (partialX (partialX (partialX (b1A2LowModelZero μ)))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 := by
  have hM := smoothPeriodicLow_b1A2LowModelZero hμ
  have hdata := periodicMixedThird_of_contDiff hM.smooth hM.periodic_x hM.periodic_y
  exact periodicKernel2_eq_third_outer hdata.continuous_m hdata.continuous_mx3
    hdata.periodic_x_m hdata.periodic_x_mx1 hdata.periodic_x_mx2
    hdata.deriv_x_m hdata.deriv_x_mx1 hdata.deriv_x_mx2
    hdata.continuous_x_mx2 hdata.continuous_x_mx3 n hn

/-- Exact oscillatory formula under three inner integrations by parts. -/
theorem periodicKernel2_b1A2LowModelZero_third_inner {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 (b1A2LowModelZero μ) n =
      periodicKernel2 (partialY (partialY (partialY (b1A2LowModelZero μ)))) n /
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 := by
  have hM := smoothPeriodicLow_b1A2LowModelZero hμ
  have hdata := periodicMixedThird_of_contDiff hM.smooth hM.periodic_x hM.periodic_y
  exact periodicKernel2_eq_third_inner hdata.periodic_y_m hdata.periodic_y_my1
    hdata.periodic_y_my2 hdata.deriv_y_m hdata.deriv_y_my1 hdata.deriv_y_my2
    hdata.continuous_y_my2 hdata.continuous_y_my3 n hn

/-- The exact unresolved outer-cubic numerator, with the nonzero Fourier
factor cleared. -/
theorem periodicKernel2_b1A2LowModelZero_cube_residual_outer {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) (hn : n 0 ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 *
        periodicKernel2 (b1A2LowModelZero μ) n =
      periodicKernel2 (partialX (partialX (partialX (b1A2LowModelZero μ)))) n := by
  have hnC : (n 0 : ℂ) ≠ 0 := by exact_mod_cast hn
  have hden : (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero) hnC
  rw [periodicKernel2_b1A2LowModelZero_third_outer hμ n hn]
  field_simp [hden]

/-- The exact unresolved inner-cubic numerator, with the nonzero Fourier
factor cleared. -/
theorem periodicKernel2_b1A2LowModelZero_cube_residual_inner {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) (hn : n 1 ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 *
        periodicKernel2 (b1A2LowModelZero μ) n =
      periodicKernel2 (partialY (partialY (partialY (b1A2LowModelZero μ)))) n := by
  have hnC : (n 1 : ℂ) ≠ 0 := by exact_mod_cast hn
  have hden : (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 3 ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero) hnC
  rw [periodicKernel2_b1A2LowModelZero_third_inner hμ n hn]
  field_simp [hden]

end
end SquareIce.MassiveMultiplier
