import SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

set_option autoImplicit false

/-!
# Two-sided fixed-width balanced probabilities

The exact width-two transfer enumeration gives an exact balanced probability at
every positive even transverse length.  The standalone central term together
with the `j = m` diagonal contribution gives a positive, scale-explicit lower
bound.  Together
with the existing upper obstruction this is a two-sided statement on the
literal `2 × (2m)` rectangular ice torus.  It is not a uniform positive floor,
a square/rectangle limit, or a plane realization theorem.
-/

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoProbability

open SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
open SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer
open SquareIce.TorusLimit.NativeBalancedTwoRowExact
open SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

noncomputable section

/-- The exact balanced probability on every literal `2 × (2*(k+1))` torus. -/
theorem rectBalancedProbability_even (k : ℕ) :
    rectBalancedProbability 2 (2 * (k + 1)) =
      ((2 * Nat.choose (2 * (k + 1)) (k + 1) +
        2 * ∑ j ∈ Finset.range (k + 2),
          Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j : ℕ) : ℝ) /
        ((2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1 : ℕ) : ℝ) := by
  have ht := card_all_widthTwo (2 * k + 1)
  simp only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at ht
  rw [rectBalancedProbability_eq_card, card_balanced_even k, ht]

/-- The standalone central term and the `j = m` diagonal contribution give
`4*C(2m,m)` balanced states at transverse length `2m`. -/
theorem four_mul_choose_le_card_balanced_even (k : ℕ) :
    4 * Nat.choose (2 * (k + 1)) (k + 1) ≤
      Fintype.card (RectBalancedEnvironment 2 (2 * (k + 1))) := by
  rw [card_balanced_even]
  have hs : Nat.choose (2 * (k + 1)) (k + 1) ≤
      ∑ j ∈ Finset.range (k + 2),
        Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j := by
    have h := Finset.single_le_sum
      (f := fun j => Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j)
      (fun j _ => Nat.zero_le
        (Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j))
      (show k + 1 ∈ Finset.range (k + 2) by simp)
    simpa using h
  omega

/-- Scale-explicit positive lower bound for the actual even-length balanced
probability.  The numerator and denominator are integers before casting. -/
theorem four_mul_choose_div_total_le_rectBalancedProbability_even (k : ℕ) :
    ((4 * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) /
        ((2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1 : ℕ) : ℝ) ≤
      rectBalancedProbability 2 (2 * (k + 1)) := by
  rw [rectBalancedProbability_even]
  have hcard := four_mul_choose_le_card_balanced_even k
  rw [card_balanced_even] at hcard
  have hnum : ((4 * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) ≤
      ((2 * Nat.choose (2 * (k + 1)) (k + 1) +
        2 * ∑ j ∈ Finset.range (k + 2),
          Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hdenNat : 0 < 2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1 := by
    positivity
  have hden : (0 : ℝ) <
      ((2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Every positive even transverse length has strictly positive balanced
probability on the actual width-two carrier. -/
theorem rectBalancedProbability_even_pos (k : ℕ) :
    0 < rectBalancedProbability 2 (2 * (k + 1)) := by
  have hchoose : 0 < Nat.choose (2 * (k + 1)) (k + 1) :=
    Nat.choose_pos (by omega)
  have hnumNat : 0 < 4 * Nat.choose (2 * (k + 1)) (k + 1) := by
    omega
  have hdenNat : 0 < 2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1 := by
    positivity
  have hfloor : (0 : ℝ) <
      ((4 * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) /
        ((2 * 2 ^ (2 * (k + 1)) + 3 ^ (2 * (k + 1)) + 1: ℕ) : ℝ) := by
    apply div_pos
    · exact_mod_cast hnumNat
    · exact_mod_cast hdenNat
  exact lt_of_lt_of_le hfloor (four_mul_choose_div_total_le_rectBalancedProbability_even k)

/-- Two-sided balanced-probability control at every even transverse length at
least four.  The lower expression is scale-explicit and is not asserted to be
uniform in `k`. -/
theorem rectBalancedProbability_even_two_sided (k : ℕ) :
    ((4 * Nat.choose (2 * (k + 2)) (k + 2) : ℕ) : ℝ) /
        ((2 * 2 ^ (2 * (k + 2)) + 3 ^ (2 * (k + 2)) + 1 : ℕ) : ℝ) ≤
      rectBalancedProbability 2 (2 * (k + 2)) ∧
    rectBalancedProbability 2 (2 * (k + 2)) ≤ 1 / 2 := by
  refine ⟨?_, rectBalancedProbability_le_half k⟩
  simpa only [show k + 1 + 1 = k + 2 by omega] using
    four_mul_choose_div_total_le_rectBalancedProbability_even (k + 1)

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoProbability
