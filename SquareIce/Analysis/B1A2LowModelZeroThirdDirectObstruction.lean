import SquareIce.Analysis.B1A2LowModelZeroThirdAngular

/-!
# Obstruction to the direct unweighted third-residual estimate

The outer/inner integration-by-parts formulas leave a third-derivative Fourier
coefficient. This file evaluates the literal pure and mixed third derivatives on mass
curves `μ = z²` with an arcsin frequency. The pure outer
derivative has magnitude `2*(2π)^3*sqrt(1-z²)/z` at `y = 0`; the mixed
third derivative has magnitude `2*(2π)^3*sqrt(1-z²)/z^3`. Hence no
mass-independent unweighted supremum is available. This rules out only the
direct supremum shortcut; it is not a counterexample to the singular Calderón--Zygmund kernel estimate.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier
noncomputable section
open DiscreteMikhlin
set_option maxHeartbeats 800000

/-- The tight-core statement with the arcsin frequency in the outer slot. -/
lemma b1A2LowCutoffRho_arcsin_left {z : ℝ} (hz : 0 < z) (hz16 : z ≤ 1 / 16) :
    b1A2LowCutoffRho (Real.arcsin z / (2 * Real.pi)) 0 < (1 / 16 : ℝ) := by
  have harg : 2 * Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z := by
    field_simp [Real.pi_ne_zero]
  have hsine : Real.sin (1 / 4 : ℝ) > 1 / 8 := by
    have hb := Real.mul_abs_le_abs_sin (x := (1 / 4 : ℝ)) (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.pi_gt_three])
    have hp : 0 < Real.sin (1 / 4 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hp] at hb
    have hcoef : (1 / 8 : ℝ) < 2 / Real.pi * (1 / 4) := by
      rw [show 2 / Real.pi * (1 / 4 : ℝ) = 1 / (2 * Real.pi) by ring]
      apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)
        (by positivity : (0 : ℝ) < 2 * Real.pi)).2
      nlinarith [Real.pi_lt_four]
    exact hcoef.trans_le hb
  have harc : Real.arcsin z ≤ 1 / 4 := by
    apply (Real.arcsin_le_iff_le_sin
      (x := z) (y := (1 / 4 : ℝ)) ⟨by linarith, by linarith⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_gt_three]⟩).2
    exact hz16.trans (by linarith)
  have harc0 : 0 ≤ Real.arcsin z := Real.arcsin_nonneg.mpr hz.le
  have hsin2 : Real.sin (Real.pi * (Real.arcsin z / (2 * Real.pi))) ^ 2 ≤
      (Real.arcsin z / 2) ^ 2 := by
    have hh := Real.sin_sq_le_sq (x := Real.pi * (Real.arcsin z / (2 * Real.pi)))
    have he : Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z / 2 := by
      field_simp [Real.pi_ne_zero]
    simpa only [he] using hh
  rw [b1A2LowCutoffRho, mul_zero, Real.sin_zero]
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  calc
    _ ≤ (Real.arcsin z / 2) ^ 2 := hsin2
    _ ≤ (1 / 8 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ < (1 / 16 : ℝ) := by norm_num

/-- Pure outer third derivative on the mass curve, with zero inner frequency. -/
lemma b1A2LocalRieszRealDxxx_arcsin_zero {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    b1A2LocalRieszRealDxxx (z ^ 2) (Real.arcsin z / (2 * Real.pi)) 0 =
      (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z := by
  have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
  have harg : 2 * Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z := by
    field_simp [Real.pi_ne_zero]
  unfold b1A2LocalRieszRealDxxx b1A2LocalDenominator b1A2LocalSine
  norm_num only [mul_zero, Real.sin_zero, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, zero_sub, one_pow, sub_zero,
    mul_zero, zero_mul, add_zero, sub_zero]
  rw [harg, Real.sin_arcsin (by linarith) hz1, Real.cos_arcsin]
  field_simp [hz.ne']
  ring

/-- Literal zero-model pure outer residual on the mass curve. -/
lemma partialXXX_b1A2LowModelZero_arcsin_zero {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hz16 : z ≤ 1 / 16) :
    partialX (partialX (partialX (b1A2LowModelZero (z ^ 2))))
        (Real.arcsin z / (2 * Real.pi)) 0 =
      ((2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z : ℝ) : ℂ) := by
  rw [(b1A2LowModelZero_third_derivatives_core
    (x := Real.arcsin z / (2 * Real.pi)) (y := 0) (sq_pos_of_pos hz)
    (b1A2LowCutoffRho_arcsin_left hz hz16)).1]
  rw [b1A2LocalRieszDxxx, b1A2LocalRieszRealDxxx_arcsin_zero hz hz1]
  push_cast
  ring

/-- The exact `D_xxy` derivative on the outer-coordinate axis. -/
lemma b1A2LocalRieszRealDxxy_zero {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    b1A2LocalRieszRealDxxy μ 0 y =
      -4 * (2 * Real.pi) ^ 3 *
        (Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * y)) /
          (μ + Real.sin (2 * Real.pi * y) ^ 2) ^ 2 := by
  have hD : μ + Real.sin (2 * Real.pi * y) ^ 2 ≠ 0 := by positivity
  unfold b1A2LocalRieszRealDxxy b1A2LocalDenominator b1A2LocalSine
  norm_num only [mul_zero, Real.sin_zero, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, zero_sub, one_pow, sub_zero,
    mul_zero, zero_mul, add_zero, sub_zero]
  field_simp [hD]
  ring

/-- Evaluation on the curve where the inner sine squared equals the mass. -/
lemma b1A2LocalRieszRealDxxy_arcsin {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    b1A2LocalRieszRealDxxy (z ^ 2) 0 (Real.arcsin z / (2 * Real.pi)) =
      -(2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z ^ 3 := by
  have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
  have harg : 2 * Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z := by
    field_simp [Real.pi_ne_zero]
  rw [b1A2LocalRieszRealDxxy_zero hz2, harg, Real.sin_arcsin (by linarith) hz1,
    Real.cos_arcsin]
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz.ne'
  field_simp [hz.ne', hz3]
  ring

/-- The same evaluation for the literal zero model, whenever the chosen point
is in its tight cutoff core. -/
lemma partialYXX_b1A2LowModelZero_arcsin {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hρ : b1A2LowCutoffRho 0 (Real.arcsin z / (2 * Real.pi)) < (1 / 16 : ℝ)) :
    partialY (partialX (partialX (b1A2LowModelZero (z ^ 2)))) 0
        (Real.arcsin z / (2 * Real.pi)) =
      ((-2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z ^ 3 : ℝ) : ℂ) := by
  rw [(b1A2LowModelZero_third_derivatives_core (x := 0)
    (y := Real.arcsin z / (2 * Real.pi)) (sq_pos_of_pos hz) hρ).2.2.1]
  rw [b1A2LocalRieszDxxy, b1A2LocalRieszRealDxxy_arcsin hz hz1]
  push_cast
  ring

/-- The arcsin evaluation point lies in the tight core for sufficiently small
positive `z`. -/
lemma b1A2LowCutoffRho_arcsin_lt {z : ℝ} (hz : 0 < z) (hz16 : z ≤ 1 / 16) :
    b1A2LowCutoffRho 0 (Real.arcsin z / (2 * Real.pi)) < (1 / 16 : ℝ) := by
  have hz1 : z ≤ 1 := by linarith
  have harg : 2 * Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z := by
    field_simp [Real.pi_ne_zero]
  have hsine : Real.sin (1 / 4 : ℝ) > 1 / 8 := by
    have hb := Real.mul_abs_le_abs_sin (x := (1 / 4 : ℝ)) (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.pi_gt_three])
    have hp : 0 < Real.sin (1 / 4 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hp] at hb
    have hcoef : (1 / 8 : ℝ) < 2 / Real.pi * (1 / 4) := by
      rw [show 2 / Real.pi * (1 / 4 : ℝ) = 1 / (2 * Real.pi) by ring]
      apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)
        (by positivity : (0 : ℝ) < 2 * Real.pi)).2
      nlinarith [Real.pi_lt_four]
    exact hcoef.trans_le hb
  have harc : Real.arcsin z ≤ 1 / 4 := by
    apply (Real.arcsin_le_iff_le_sin
      (x := z) (y := (1 / 4 : ℝ)) ⟨by linarith, hz1⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_gt_three]⟩).2
    exact hz16.trans (by linarith)
  have harc0 : 0 ≤ Real.arcsin z := Real.arcsin_nonneg.mpr hz.le
  have hsin2 : Real.sin (Real.pi * (Real.arcsin z / (2 * Real.pi))) ^ 2 ≤
      (Real.arcsin z / 2) ^ 2 := by
    have hh := Real.sin_sq_le_sq (x := Real.pi * (Real.arcsin z / (2 * Real.pi)))
    have he : Real.pi * (Real.arcsin z / (2 * Real.pi)) = Real.arcsin z / 2 := by
      field_simp [Real.pi_ne_zero]
    simpa only [he] using hh
  rw [b1A2LowCutoffRho, mul_zero, Real.sin_zero]
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  calc
    _ ≤ (Real.arcsin z / 2) ^ 2 := hsin2
    _ ≤ (1 / 8 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ < (1 / 16 : ℝ) := by norm_num

/-- The exact outer third-order residual cannot use a mass-independent
unweighted supremum of its numerator. -/
theorem no_mass_independent_b1A2LowModelZero_outer_third_derivative_sup_bound :
    ¬ ∃ C : ℝ, ∀ μ > 0, ∀ x y,
      ‖partialX (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤ C := by
  rintro ⟨C, hC⟩
  let A : ℝ := |C| + 32
  let z : ℝ := A⁻¹
  have hA : 32 ≤ A := by dsimp [A]; linarith [abs_nonneg C]
  have hA0 : 0 < A := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := (inv_le_one₀ hA0).2 (by linarith)
  have hz16 : z ≤ 1 / 16 := by
    have hi : A⁻¹ ≤ (16 : ℝ)⁻¹ :=
      (inv_le_inv₀ hA0 (by norm_num)).2 (by linarith)
    simpa [z] using hi
  let μ : ℝ := z ^ 2
  let x : ℝ := Real.arcsin z / (2 * Real.pi)
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hb := hC μ hμ x 0
  rw [partialXXX_b1A2LowModelZero_arcsin_zero hz hz1 hz16] at hb
  have hspos : 0 < Real.sqrt (1 - z ^ 2) :=
    Real.sqrt_pos.2 (show 0 < 1 - z ^ 2 by nlinarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - z ^ 2) := by
    have hzle : z ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
    have hs : (1 / 4 : ℝ) ≤ (1 - z ^ 2) := by linarith
    have hsqrt' : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 - z ^ 2) :=
      Real.sqrt_le_sqrt hs
    rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt'
    exact hsqrt'
  have hp : (1 : ℝ) ≤ (2 * Real.pi) ^ 3 := by
    apply one_le_pow₀
    linarith [Real.pi_gt_three]
  have hlower : (2 * Real.pi) ^ 3 / z ≤
      2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z := by
    calc
      (2 * Real.pi) ^ 3 / z ≤
          ((2 * Real.pi) ^ 3 * (2 * Real.sqrt (1 - z ^ 2))) / z := by
        apply div_le_div_of_nonneg_right _ hz.le
        have hfac : (1 : ℝ) ≤ 2 * Real.sqrt (1 - z ^ 2) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hfac
          (show 0 ≤ (2 * Real.pi) ^ 3 by positivity)]
      _ = _ := by ring
  have hAz : 1 / z = A := by dsimp [z]; field_simp
  have hbig : C < (2 * Real.pi) ^ 3 / z := by
    rw [show (2 * Real.pi) ^ 3 / z = (2 * Real.pi) ^ 3 * (1 / z) by ring, hAz]
    have hCA : C < A := by dsimp [A]; linarith [le_abs_self C]
    calc
      C < A := hCA
      _ ≤ (2 * Real.pi) ^ 3 * A := by
        have hh := mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ A)
        nlinarith
  exact (not_le_of_gt (hbig.trans_le hlower)) hb

/-- No mass-independent supremum can dominate the unweighted third derivative
appearing in the direct Fourier residual. This is an obstruction only to the
undifferentiated-supremum shortcut, not to the singular kernel estimate. -/
theorem no_mass_independent_b1A2LowModelZero_third_derivative_sup_bound :
    ¬ ∃ C : ℝ, ∀ μ > 0, ∀ x y,
      ‖partialY (partialX (partialX (b1A2LowModelZero μ))) x y‖ ≤ C := by
  rintro ⟨C, hC⟩
  let A : ℝ := |C| + 32
  let z : ℝ := A⁻¹
  have hA : 32 ≤ A := by dsimp [A]; linarith [abs_nonneg C]
  have hA0 : 0 < A := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    exact (inv_le_one₀ hA0).2 (by linarith)
  have hz16 : z ≤ 1 / 16 := by
    have hi : A⁻¹ ≤ (16 : ℝ)⁻¹ :=
      (inv_le_inv₀ hA0 (by norm_num)).2 (by linarith)
    simpa [z] using hi
  let μ : ℝ := z ^ 2
  let y : ℝ := Real.arcsin z / (2 * Real.pi)
  have hμ : 0 < μ := sq_pos_of_pos hz
  have hb := hC μ hμ 0 y
  rw [partialYXX_b1A2LowModelZero_arcsin hz hz1 (b1A2LowCutoffRho_arcsin_lt hz hz16)] at hb
  have hspos : 0 < Real.sqrt (1 - z ^ 2) :=
    Real.sqrt_pos.2 (show 0 < 1 - z ^ 2 by nlinarith)
  have hsign : -2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z ^ 3 < 0 := by
    apply div_neg_of_neg_of_pos _ (pow_pos hz 3)
    have hp0 : 0 < (2 * Real.pi) ^ 3 := by positivity
    have hn : 0 < 2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) := by positivity
    nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hsign] at hb
  replace hb : 2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z ^ 3 ≤ C := by
    convert hb using 1
    ring
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - z ^ 2) := by
    have hzle : z ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
    have hs : (1 / 4 : ℝ) ≤ (1 - z ^ 2) := by linarith
    have hsqrt' : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 - z ^ 2) :=
      Real.sqrt_le_sqrt hs
    rw [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt'
    exact hsqrt'
  have hp : (1 : ℝ) ≤ (2 * Real.pi) ^ 3 := by
    apply one_le_pow₀
    linarith [Real.pi_gt_three]
  have hz3 : 0 < z ^ 3 := pow_pos hz 3
  have hlower : (2 * Real.pi) ^ 3 / z ^ 3 ≤
      2 * (2 * Real.pi) ^ 3 * Real.sqrt (1 - z ^ 2) / z ^ 3 := by
    calc
      (2 * Real.pi) ^ 3 / z ^ 3 ≤
          ((2 * Real.pi) ^ 3 * (2 * Real.sqrt (1 - z ^ 2))) / z ^ 3 := by
        apply div_le_div_of_nonneg_right _ hz3.le
        have hfac : (1 : ℝ) ≤ 2 * Real.sqrt (1 - z ^ 2) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hfac
          (show 0 ≤ (2 * Real.pi) ^ 3 by positivity)]
      _ = _ := by ring
  have hAz : 1 / z = A := by dsimp [z]; field_simp
  have htriple : A ^ 3 = 1 / z ^ 3 := by
    rw [← hAz]
    field_simp
  have hbig : C < (2 * Real.pi) ^ 3 / z ^ 3 := by
    rw [show (2 * Real.pi) ^ 3 / z ^ 3 =
      (2 * Real.pi) ^ 3 * (1 / z ^ 3) by ring, ← htriple]
    have hCA : C < A := by dsimp [A]; linarith [le_abs_self C]
    calc
      C < A := hCA
      _ ≤ A ^ 3 := by nlinarith [sq_nonneg A]
      _ ≤ (2 * Real.pi) ^ 3 * A ^ 3 := by
        have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ A ^ 3 by positivity)
        nlinarith
  exact (not_le_of_gt (hbig.trans_le hlower)) hb

end
end SquareIce.MassiveMultiplier
