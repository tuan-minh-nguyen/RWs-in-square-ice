import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Fourth moments of the old cell average

The second moment obtained by summing the spatial covariances and the
sixth moment obtained from the individual cells suffice for the fourth
moment in the short-interval comparison.
-/

namespace SquareIce.FiniteCell

open MeasureTheory Real
open scoped ENNReal

private theorem integral_norm_four_le_of_six
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : MemLp f 6 μ) :
    (∫ ω, ‖f ω‖ ^ 4 ∂μ) ≤ sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) *
      sqrt (∫ ω, ‖f ω‖ ^ 6 ∂μ) := by
  have htwo : MemLp (fun ω => ‖f ω‖) 2 μ := (hf.mono_exponent (by norm_num)).norm
  have hnorm : MemLp (fun ω => ‖f ω‖ ^ 3) 2 μ := by
    have h := hf.norm_rpow_div (3 : ℝ≥0∞)
    have hp : (6 : ℝ≥0∞) / 3 = 2 := by
      calc
        _ = ENNReal.ofReal (6 / 3) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          norm_num
        _ = _ := by norm_num
    simpa only [hp, ENNReal.toReal_ofNat, rpow_ofNat] using h
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun ω => ‖f ω‖) (g := fun ω => ‖f ω‖ ^ 3)
    (ae_of_all μ fun ω => norm_nonneg (f ω))
    (ae_of_all μ fun ω => pow_nonneg (norm_nonneg (f ω)) 3)
    (by simpa only [ENNReal.ofReal_ofNat] using htwo)
    (by simpa only [ENNReal.ofReal_ofNat] using hnorm)
  simpa only [← pow_succ', rpow_two, ← pow_mul, ← sqrt_eq_rpow] using h

/-- The fourth moment needed for the short comparison. The input second
moment is the spatial averaging bound. The sixth-moment input has only
polynomial growth in the scalar coefficient. -/
theorem integral_cellAverage_norm_four_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : MemLp f 6 μ)
    {u r R L a η n K₂ K₆ : ℝ} (hu : 1 ≤ u) (hr : 0 < r) (hR : 0 < R) (hL : 0 < L)
    (hη : 0 < η) (hK₂ : 0 ≤ K₂) (hK₆ : 0 ≤ K₆)
    (hsmall : R / r ≤ 10 * u ^ a)
    (hlarge : u ^ (max (a + (8 * n + 8) / η) ((8 * n + 8) / 4)) ≤ L / r)
    (h₂ : (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ K₂ * u ^ 2 * ((R / L) ^ η + (r / L) ^ (4 : ℝ)))
    (h₆ : (∫ ω, ‖f ω‖ ^ 6 ∂μ) ≤ K₆ * u ^ 6) :
    (∫ ω, ‖f ω‖ ^ 4 ∂μ) ≤ sqrt (K₂ * ((10 : ℝ) ^ η + 1) * K₆) * u ^ (-4 * n) := by
  let b := max (a + (8 * n + 8) / η) ((8 * n + 8) / 4)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hsmallSide : r / L ≤ u ^ (-b) := by
    rw [rpow_neg hu0.le]
    simpa only [inv_div] using
      (inv_le_inv₀ (div_pos hL hr) (rpow_pos_of_pos hu0 b)).2 hlarge
  have hlargeSide : R / L ≤ 10 * u ^ (a - b) := by
    calc
      _ = (R / r) * (r / L) := by field_simp
      _ ≤ (10 * u ^ a) * u ^ (-b) :=
        mul_le_mul hsmall hsmallSide (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← rpow_add hu0, sub_eq_add_neg]
  have hb₁ : (a - b) * η ≤ -(8 * n + 8) := by
    have h := le_max_left (a + (8 * n + 8) / η) ((8 * n + 8) / 4)
    have h' := (div_le_iff₀ hη).1 (show (8 * n + 8) / η ≤ b - a by
      change a + _ ≤ b at h
      linarith)
    linarith
  have hb₂ : -b * 4 ≤ -(8 * n + 8) := by
    have h := le_max_right (a + (8 * n + 8) / η) ((8 * n + 8) / 4)
    change (8 * n + 8) / 4 ≤ b at h
    linarith
  have hratio₁ : (R / L) ^ η ≤ (10 : ℝ) ^ η * u ^ (-(8 * n + 8)) := by
    have h := rpow_le_rpow (div_nonneg hR.le hL.le) hlargeSide hη.le
    rw [mul_rpow (by norm_num) (rpow_nonneg hu0.le _), ← rpow_mul hu0.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hu hb₁) (by positivity))
  have hratio₂ : (r / L) ^ (4 : ℝ) ≤ u ^ (-(8 * n + 8)) := by
    have h := rpow_le_rpow (div_nonneg hr.le hL.le) hsmallSide (by norm_num : (0 : ℝ) ≤ 4)
    rw [← rpow_mul hu0.le] at h
    exact h.trans (rpow_le_rpow_of_exponent_le hu hb₂)
  have hsq : (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ K₂ * ((10 : ℝ) ^ η + 1) * u ^ (-(8 * n + 6)) := by
    calc
      _ ≤ K₂ * u ^ 2 * ((10 : ℝ) ^ η * u ^ (-(8 * n + 8)) + u ^ (-(8 * n + 8))) :=
        h₂.trans (mul_le_mul_of_nonneg_left (add_le_add hratio₁ hratio₂) (by positivity))
      _ = K₂ * ((10 : ℝ) ^ η + 1) * ((u ^ 2) * u ^ (-(8 * n + 8))) := by ring
      _ = _ := by
        rw [← rpow_two u, ← rpow_add hu0]
        congr 2
        ring
  refine (integral_norm_four_le_of_six hf).trans ?_
  calc
    _ ≤ sqrt (K₂ * ((10 : ℝ) ^ η + 1) * u ^ (-(8 * n + 6))) * sqrt (K₆ * u ^ 6) :=
      mul_le_mul (sqrt_le_sqrt hsq) (sqrt_le_sqrt h₆) (sqrt_nonneg _) (sqrt_nonneg _)
    _ = sqrt ((K₂ * ((10 : ℝ) ^ η + 1) * K₆) * (u ^ (-(8 * n + 6)) * u ^ (6 : ℝ))) := by
      rw [← sqrt_mul (by positivity)]
      congr 1
      norm_cast
      ring
    _ = sqrt ((K₂ * ((10 : ℝ) ^ η + 1) * K₆) * u ^ (-8 * n)) := by
      rw [← rpow_add hu0]
      congr 3
      ring
    _ = _ := by
      rw [sqrt_mul (by positivity), sqrt_eq_rpow (u ^ (-8 * n)), ← rpow_mul hu0.le]
      have h : (-8 * n) * (1 / 2 : ℝ) = -4 * n := by ring
      rw [h]

end SquareIce.FiniteCell
