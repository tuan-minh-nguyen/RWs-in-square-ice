/-
Scalar recursions and telescoping comparisons used by `celall`.

These results do not assert `celshort`, `celwide`, or any model estimate.  They
turn the increments obtained from those propositions into exact algebraic
bounds, keeping all constants explicit.
-/
import Mathlib

open scoped BigOperators

namespace SquareIce.Analysis.CutoffComparison

/-- From `a * s^(3/4) ≤ delta ≤ b * s^(3/4)` and `1 ≤ s`, the squared
coefficient increment is bounded with the exact lower constant `2a` and upper
constant `2b+b²`.  The latter includes the square of the increment. -/
theorem squared_step_sandwich {s delta a b : ℝ} (hs : 1 ≤ s)
    (ha : 0 ≤ a)
    (hlower : a * s ^ (3 / 4 : ℝ) ≤ delta)
    (hupper : delta ≤ b * s ^ (3 / 4 : ℝ)) :
    2 * a * s ^ (7 / 4 : ℝ) ≤ (s + delta) ^ 2 - s ^ 2 ∧
      (s + delta) ^ 2 - s ^ 2 ≤ (2 * b + b ^ 2) * s ^ (7 / 4 : ℝ) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let x := s ^ (3 / 4 : ℝ)
  let w := s ^ (7 / 4 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hs0.le _
  have hw : 0 ≤ w := Real.rpow_nonneg hs0.le _
  have hsw : s * x = w := by
    calc
      s * x = s ^ (1 : ℝ) * s ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ (1 + (3 / 4 : ℝ)) := (Real.rpow_add hs0 _ _).symm
      _ = w := by norm_num [w]
  have hxw : x ^ 2 ≤ w := by
    calc
      x ^ 2 = (s ^ (3 / 4 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast x 2).symm
      _ = s ^ ((3 / 4 : ℝ) * 2) := (Real.rpow_mul hs0.le _ _).symm
      _ = s ^ (3 / 2 : ℝ) := by norm_num
      _ ≤ s ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hdelta : 0 ≤ delta := (mul_nonneg ha hx).trans hlower
  have hbDelta : 0 ≤ b * x := hdelta.trans hupper
  have hlo : 2 * a * w ≤ 2 * s * delta := by
    calc
      2 * a * w = 2 * s * (a * x) := by rw [← hsw]; ring
      _ ≤ 2 * s * delta := mul_le_mul_of_nonneg_left hlower (by positivity)
  have hhi : 2 * s * delta ≤ 2 * b * w := by
    calc
      2 * s * delta ≤ 2 * s * (b * x) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = 2 * b * w := by rw [← hsw]; ring
  have hdeltaSq : delta ^ 2 ≤ b ^ 2 * w := by
    calc
      delta ^ 2 ≤ (b * x) ^ 2 := (sq_le_sq₀ hdelta hbDelta).2 hupper
      _ = b ^ 2 * x ^ 2 := by ring
      _ ≤ b ^ 2 * w := mul_le_mul_of_nonneg_left hxw (sq_nonneg b)
  change 2 * a * w ≤ (s + delta) ^ 2 - s ^ 2 ∧
    (s + delta) ^ 2 - s ^ 2 ≤ (2 * b + b ^ 2) * w
  constructor <;> nlinarith

/-- Pointwise comparison of complete-cycle increments.  In the application,
`q j = s_(j+1)² - s_j²`, `ell j = log R_j`, and `w j = s_j^(7/4)`. -/
theorem cycle_increment_comparison {q ell w : ℕ → ℝ} {a b c C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C)
    (hqlow : ∀ j, c * w j ≤ q (j + 1) - q j)
    (hqhigh : ∀ j, q (j + 1) - q j ≤ C * w j)
    (hellow : ∀ j, a * w j ≤ ell (j + 1) - ell j)
    (helhigh : ∀ j, ell (j + 1) - ell j ≤ b * w j) (j : ℕ) :
    (a / C) * (q (j + 1) - q j) ≤ ell (j + 1) - ell j ∧
      ell (j + 1) - ell j ≤ (b / c) * (q (j + 1) - q j) := by
  constructor
  · calc
      (a / C) * (q (j + 1) - q j) ≤ (a / C) * (C * w j) :=
        mul_le_mul_of_nonneg_left (hqhigh j) (div_nonneg ha hC.le)
      _ = a * w j := by field_simp [ne_of_gt hC]
      _ ≤ ell (j + 1) - ell j := hellow j
  · calc
      ell (j + 1) - ell j ≤ b * w j := helhigh j
      _ = (b / c) * (c * w j) := by field_simp [ne_of_gt hc]
      _ ≤ (b / c) * (q (j + 1) - q j) :=
        mul_le_mul_of_nonneg_left (hqlow j) (div_nonneg hb hc.le)

/-- Telescoped form of `celgrow`, with no hidden asymptotic equality. -/
theorem cycle_growth_comparison {q ell w : ℕ → ℝ} {a b c C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C)
    (hqlow : ∀ j, c * w j ≤ q (j + 1) - q j)
    (hqhigh : ∀ j, q (j + 1) - q j ≤ C * w j)
    (hellow : ∀ j, a * w j ≤ ell (j + 1) - ell j)
    (helhigh : ∀ j, ell (j + 1) - ell j ≤ b * w j) (n : ℕ) :
    (a / C) * (q n - q 0) ≤ ell n - ell 0 ∧
      ell n - ell 0 ≤ (b / c) * (q n - q 0) := by
  have hpoint := cycle_increment_comparison ha hb hc hC hqlow hqhigh hellow helhigh
  constructor
  · calc
      (a / C) * (q n - q 0) =
          ∑ j ∈ Finset.range n, (a / C) * (q (j + 1) - q j) := by
        conv_lhs => rw [← Finset.sum_range_sub q n]
        rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range n, (ell (j + 1) - ell j) :=
        Finset.sum_le_sum fun j _ ↦ (hpoint j).1
      _ = ell n - ell 0 := Finset.sum_range_sub ell n
  · calc
      ell n - ell 0 = ∑ j ∈ Finset.range n, (ell (j + 1) - ell j) :=
        (Finset.sum_range_sub ell n).symm
      _ ≤ ∑ j ∈ Finset.range n, (b / c) * (q (j + 1) - q j) :=
        Finset.sum_le_sum fun j _ ↦ (hpoint j).2
      _ = (b / c) * (q n - q 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub]

/-- Iteration of the short-comparison affine contraction, retaining the full
geometric sum. -/
theorem affine_contraction_iter {theta eta : ℝ} (htheta : 0 ≤ theta)
    {d : ℕ → ℝ} (hstep : ∀ j, d (j + 1) ≤ theta * d j + eta) (n : ℕ) :
    d n ≤ theta ^ n * d 0 + eta * ∑ j ∈ Finset.range n, theta ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmulsum : theta * (∑ j ∈ Finset.range n, theta ^ j) =
          ∑ j ∈ Finset.range n, theta ^ (j + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      calc
        d (n + 1) ≤ theta * d n + eta := hstep n
        _ ≤ theta * (theta ^ n * d 0 + eta *
            ∑ j ∈ Finset.range n, theta ^ j) + eta :=
          add_le_add (mul_le_mul_of_nonneg_left ih htheta) (le_refl eta)
        _ = theta ^ (n + 1) * d 0 + eta *
            ∑ j ∈ Finset.range (n + 1), theta ^ j := by
          calc
            theta * (theta ^ n * d 0 + eta *
                ∑ j ∈ Finset.range n, theta ^ j) + eta =
              theta ^ (n + 1) * d 0 + eta *
                (theta * (∑ j ∈ Finset.range n, theta ^ j) + 1) := by ring
            _ = theta ^ (n + 1) * d 0 + eta *
                ∑ j ∈ Finset.range (n + 1), theta ^ j := by
              rw [hmulsum, Finset.sum_range_succ']
              ring

/-- The numerical choice of a fixed number of contractions in `celall`. -/
theorem exists_contraction_power_mul_lt_quarter {theta C : ℝ}
    (htheta : theta < 1) (hC : 0 < C) :
    ∃ T : ℕ, theta ^ T * C < 1 / 4 := by
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1 / 4 : ℝ) / C by positivity) htheta
  refine ⟨T, ?_⟩
  calc
    theta ^ T * C < ((1 / 4 : ℝ) / C) * C := mul_lt_mul_of_pos_right hT hC
    _ = 1 / 4 := by field_simp [ne_of_gt hC]

end SquareIce.Analysis.CutoffComparison
