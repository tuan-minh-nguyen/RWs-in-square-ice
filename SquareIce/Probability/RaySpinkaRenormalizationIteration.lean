import SquareIce.Probability.RaySpinkaAbsoluteCrossingSelection

/-!
# Exact iteration of DCHLRR's renormalization inequality

The primary source is DCHLRR, arXiv:1911.00092v2, Proposition 4.5 on page 26
(equation (4.14)) and its use on page 31 (equation (4.32)).  The recurrence
`a (10*n) ≤ C * (a n)^2` and the small initial scale are explicit hypotheses;
this file proves the iteration, not the probabilistic renormalization theorem.
-/

open scoped BigOperators ENNReal

namespace SquareIce.RaySpinka.RenormalizationIteration

noncomputable section

/-- The normalized error `C * a (10^r*m0)` is at most `2^(-2^r)`.
This exposes the constants in DCHLRR (4.32), with no logarithm rounding. -/
theorem normalized_scale_le_half_pow {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (ha : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, 1 ≤ n → a (10 * n) ≤ C * (a n)^2)
    (m0 : ℕ) (hm0pos : 0 < m0) (hm0 : a m0 < (2 * C)⁻¹) :
    ∀ r : ℕ, C * a (10 ^ r * m0) ≤ (1 / 2 : ℝ) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
      simp only [pow_zero, one_mul, pow_one]
      apply le_of_lt
      calc
        C * a m0 < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left hm0 hC
        _ = 1 / 2 := by field_simp [ne_of_gt hC]
  | succ r ih =>
      have hnonneg : 0 ≤ C * a (10 ^ r * m0) := mul_nonneg hC.le (ha _)
      have hidx : 10 ^ (r + 1) * m0 = 10 * (10 ^ r * m0) := by
        rw [pow_succ]
        ring
      have hr : C * a (10 ^ (r + 1) * m0) ≤ (C * a (10 ^ r * m0))^2 := by
        rw [hidx]
        calc
          C * a (10 * (10 ^ r * m0)) ≤ C * (C * (a (10 ^ r * m0))^2) :=
            mul_le_mul_of_nonneg_left (hrec _ (by positivity : 0 < 10 ^ r * m0)) hC.le
          _ = (C * a (10 ^ r * m0))^2 := by ring
      calc
        C * a (10 ^ (r + 1) * m0) ≤ (C * a (10 ^ r * m0))^2 := hr
        _ ≤ ((1 / 2 : ℝ) ^ (2 ^ r))^2 := pow_le_pow_left₀ hnonneg ih 2
        _ = (1 / 2 : ℝ) ^ (2 ^ (r + 1)) := by
          rw [← pow_mul, pow_succ]

/-- Direct iterated bound, with the explicit source constants `C₁ = C⁻¹` and
`c₁ = log 2`. -/
theorem scale_le_exp_double {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (ha : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, 1 ≤ n → a (10 * n) ≤ C * (a n)^2)
    (m0 : ℕ) (hm0pos : 0 < m0) (hm0 : a m0 < (2 * C)⁻¹) (r : ℕ) :
    a (10 ^ r * m0) ≤ C⁻¹ * Real.exp (-(Real.log 2) * (2 ^ r : ℕ)) := by
  have hb := normalized_scale_le_half_pow hC ha hrec m0 hm0pos hm0 r
  apply le_of_mul_le_mul_left _ hC
  calc
    C * a (10 ^ r * m0) ≤ (1 / 2 : ℝ) ^ (2 ^ r) := hb
    _ = Real.exp ((2 ^ r : ℕ) * Real.log (1 / 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    _ = C * (C⁻¹ * Real.exp (-(Real.log 2) * (2 ^ r : ℕ))) := by
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hlog]
      field_simp [ne_of_gt hC]

/-- **DCHLRR (4.32).**  Under precisely the (4.14) recurrence and strict
initial threshold, positive constants give double-exponential decay along
decimal scales. -/
theorem exists_exp_double_decay {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (ha : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, 1 ≤ n → a (10 * n) ≤ C * (a n)^2)
    (m0 : ℕ) (hm0pos : 0 < m0) (hm0 : a m0 < (2 * C)⁻¹) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ r : ℕ, a (10 ^ r * m0) ≤ C₁ * Real.exp (-c₁ * (2 ^ r : ℕ)) := by
  refine ⟨C⁻¹, Real.log 2, inv_pos.mpr hC, Real.log_pos (by norm_num), ?_⟩
  intro r
  exact scale_le_exp_double hC ha hrec m0 hm0pos hm0 r

end
end SquareIce.RaySpinka.RenormalizationIteration
