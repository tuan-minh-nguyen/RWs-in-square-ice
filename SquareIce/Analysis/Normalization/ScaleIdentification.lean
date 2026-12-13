import SquareIce.Analysis.Normalization.ScaleGrowth

/-!
# Identification of the squared coefficient in the planar iteration

We write the old coefficient as $z^4$. In each complete comparison, the error
in the increment of the squared coefficient is at most a constant times $z^6$.
We sum these errors by comparing with the increments of the coefficient
raised to the power $7/4$.
-/

set_option autoImplicit false

namespace SquareIce.FiniteCell.ScaleIteration

open Real

noncomputable section

/-- At the initial scale, we bound the transverse energy by comparison with
the unit cutoff. -/
theorem initial_identification {v p p₀ G W N L : ℝ}
    (hv : 1 ≤ v) (hw : v ^ 2 ≤ W) (hL : 1 + L ≤ v ^ 2)
    (hG : 0 < G) (hP : |p - p₀| ≤ G * (1 + L))
    (hN : |p₀| + (G + 1) * W ≤ N) :
    |v ^ 2 - p| ≤ N * v ^ (7 / 4 : ℝ) := by
  have hW := (sq_nonneg v).trans hw
  have hN₀ : 0 ≤ N := le_trans (by positivity) hN
  refine le_trans ?_ (le_mul_of_one_le_right hN₀ (one_le_rpow hv (by norm_num)))
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg _)]
  have hp := abs_sub_le p p₀ 0
  rw [sub_zero, sub_zero] at hp
  linarith only [hp, hw, hN, hP, mul_le_mul_of_nonneg_left (hL.trans hw) hG.le]

/-- The short comparisons add an error of the same order as the preceding
long comparison. Here $w$ and $v$ are the coefficients before and after the
short comparisons. -/
private theorem short_squared_error {z w v p q G F h : ℝ}
    (hz : 1 ≤ z) (hG : 0 < G) (hF : 0 < F) (hw : 0 ≤ w) (hw' : w ≤ 2 * z ^ 4)
    (hv : 0 ≤ v) (hv' : v ≤ 5 / 4 * z ^ 4) (hd : |v - w| ≤ F * z ^ 2)
    (hh : h ≤ F * z ^ 2) (hP : |q - p| ≤ G * (1 + h)) :
    |v ^ 2 - w ^ 2 - (q - p)| ≤ (4 * F + G * (1 + F)) * z ^ 6 := by
  have hz₀ := zero_lt_one.trans_le hz
  have hsum : v + w ≤ 4 * z ^ 4 := by linarith only [hw', hv', pow_nonneg hz₀.le 4]
  have hdiff : |v ^ 2 - w ^ 2| ≤ F * z ^ 2 * (4 * z ^ 4) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hv hw)]
    exact mul_le_mul hsum hd (abs_nonneg _) (by positivity) |>.trans_eq (by ring)
  have hr : 1 + h ≤ (1 + F) * z ^ 6 := by
    linarith only [hh, one_le_pow₀ hz (n := 6),
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide : 2 ≤ 6)) hF.le]
  apply (abs_sub _ _).trans
  linarith only [hdiff, hP, mul_le_mul_of_nonneg_left hr hG.le]

private theorem rpow_growth {z v a : ℝ} (hz : 0 < z) (hv : z ^ 4 ≤ v)
    (hg : a / 8 * z ^ 3 ≤ v - z ^ 4) :
    a / 8 * z ^ 6 + z ^ 7 ≤ v ^ (7 / 4 : ℝ) := by
  have hv₀ := (pow_pos hz 4).trans_le hv
  have hpow : z ^ 3 ≤ v ^ (3 / 4 : ℝ) := by
    apply le_trans _ (rpow_le_rpow (by positivity) hv (by norm_num))
    simp only [← rpow_natCast, ← rpow_mul hz.le]
    norm_num
  rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, rpow_add hv₀, rpow_one]
  linarith only [mul_le_mul_of_nonneg_left hpow hv₀.le,
    mul_le_mul_of_nonneg_right hg (pow_nonneg hz.le 3)]

/-- Propagation of the error bound between consecutive completed comparisons. -/
theorem cycle_identification {z w v p q r a G F h R N : ℝ}
    (hz : 1 ≤ z) (hG : 0 < G) (hF : 0 < F) (hN : 0 ≤ N)
    (hconst : R + (4 * F + G * (1 + F)) ≤ N * (a / 8))
    (hw : z ^ 4 / 2 ≤ w) (hw' : w ≤ 2 * z ^ 4)
    (hv : z ^ 4 ≤ v) (hv' : v ≤ 5 / 4 * z ^ 4) (hd : |v - w| ≤ F * z ^ 2)
    (hg : a / 8 * z ^ 3 ≤ v - z ^ 4) (hh : h ≤ F * z ^ 2)
    (hP : |r - q| ≤ G * (1 + h))
    (hstep : |w ^ 2 - (z ^ 4) ^ 2 - (q - p)| ≤ R * z ^ 6)
    (hprev : |(z ^ 4) ^ 2 - p| ≤ N * (z ^ 4) ^ (7 / 4 : ℝ)) :
    |v ^ 2 - r| ≤ N * v ^ (7 / 4 : ℝ) := by
  have hz₀ := zero_lt_one.trans_le hz
  have hs := short_squared_error hz hG hF (le_trans (by positivity) hw) hw'
    ((pow_nonneg hz₀.le 4).trans hv) hv' hd hh hP
  rw [(fourth_powers hz₀).2.2] at hprev
  apply le_trans _ (mul_le_mul_of_nonneg_left (rpow_growth hz₀ hv hg) hN)
  have he := mul_le_mul_of_nonneg_right hconst (pow_nonneg hz₀.le 6)
  rw [abs_le]
  constructor <;> linarith only [he, abs_le.mp hprev, abs_le.mp hstep, abs_le.mp hs]

/-- Between two consecutive completed comparisons, one further long
comparison suffices. -/
theorem intermediate_identification {z w p q R N K : ℝ} (hz : 1 ≤ z)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hK : 4 * (N + R) ≤ K)
    (hw : z ^ 4 / 2 ≤ w)
    (hstep : |w ^ 2 - (z ^ 4) ^ 2 - (q - p)| ≤ R * z ^ 6)
    (hprev : |(z ^ 4) ^ 2 - p| ≤ N * (z ^ 4) ^ (7 / 4 : ℝ)) :
    |w ^ 2 - q| ≤ K * w ^ (7 / 4 : ℝ) := by
  have hz₀ := zero_lt_one.trans_le hz
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hpow : z ^ 7 ≤ 4 * w ^ (7 / 4 : ℝ) := by
    rw [← (fourth_powers hz₀).2.2]
    apply le_trans (rpow_le_rpow (pow_nonneg hz₀.le 4)
      (show z ^ 4 ≤ 2 * w by linarith only [hw]) (by norm_num))
    rw [mul_rpow (by norm_num) hw₀.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (7 / 4 : ℝ) ≤ 2 by norm_num))
    norm_num
  rw [(fourth_powers hz₀).2.2] at hprev
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide : 6 ≤ 7)) hR
  have h₂ := mul_le_mul_of_nonneg_left hpow (add_nonneg hN hR)
  have h₃ := mul_le_mul_of_nonneg_right hK (rpow_nonneg hw₀.le (7 / 4 : ℝ))
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, abs_le.mp hprev, abs_le.mp hstep]

end
end SquareIce.FiniteCell.ScaleIteration
