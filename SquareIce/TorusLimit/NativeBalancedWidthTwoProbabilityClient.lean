import SquareIce.TorusLimit.NativeBalancedWidthTwoProbability

set_option autoImplicit false

/-! Evaluated clients for the exact two-sided width-two probability bounds. -/

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoProbability.Client

open SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
open SquareIce.TorusLimit.NativeBalancedTwoRowExact
open SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction
open SquareIce.TorusLimit.NativeBalancedWidthTwoProbability

noncomputable section

/-- Exact balanced cardinality at transverse length eight; no finite ice-state
enumeration is used, only the closed transfer sum with five terms. -/
theorem card_balanced_two_eight :
    Fintype.card (RectBalancedEnvironment 2 8) = 2354 := by
  have h := card_balanced_even 3
  norm_num [Finset.sum_range_succ, Nat.choose] at h
  exact h

/-- Exact total cardinality on the same actual `2 × 8` torus. -/
theorem card_all_two_eight :
    Fintype.card (RectIceEnvironment 2 8) = 7074 := by
  have h := card_all_widthTwo 7
  norm_num at h
  exact h

/-- Exact nonempty balanced probability at the new `2 × 8` client. -/
theorem rectBalancedProbability_two_eight :
    rectBalancedProbability 2 8 = 1177 / 3537 := by
  rw [rectBalancedProbability_eq_card, card_balanced_two_eight, card_all_two_eight]
  norm_num

/-- The general exact formula specializes to the same rational number. -/
theorem rectBalancedProbability_even_three_client :
    rectBalancedProbability 2 (2 * (3 + 1)) = 1177 / 3537 := by
  rw [rectBalancedProbability_even]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Evaluated instance of the scale-explicit lower bound at size eight. -/
theorem two_eight_lower_client :
    (140 / 3537 : ℝ) ≤ rectBalancedProbability 2 8 := by
  have h := four_mul_choose_div_total_le_rectBalancedProbability_even 3
  norm_num [Nat.choose] at h
  exact h

/-- The lower bound is strict at size eight, and is genuinely nonzero. -/
theorem two_eight_strict_lower_client :
    (140 / 3537 : ℝ) < rectBalancedProbability 2 8 := by
  rw [rectBalancedProbability_two_eight]
  norm_num

/-- Evaluated two-sided client: the exact value `1177/3537` lies strictly
between the explicit positive floor and the existing upper obstruction. -/
theorem two_eight_two_sided_client :
    (140 / 3537 : ℝ) < rectBalancedProbability 2 8 ∧
      rectBalancedProbability 2 8 < 1 / 2 := by
  rw [rectBalancedProbability_two_eight]
  norm_num

/-- Direct specialization of the general two-sided theorem at size eight. -/
theorem two_eight_general_two_sided_client :
    ((4 * Nat.choose (2 * (2 + 2)) (2 + 2) : ℕ) : ℝ) /
        ((2 * 2 ^ (2 * (2 + 2)) + 3 ^ (2 * (2 + 2)) + 1 : ℕ) : ℝ) ≤
      rectBalancedProbability 2 (2 * (2 + 2)) ∧
    rectBalancedProbability 2 (2 * (2 + 2)) ≤ 1 / 2 :=
  rectBalancedProbability_even_two_sided 2

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoProbability.Client
