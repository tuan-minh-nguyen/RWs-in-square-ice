import SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth

set_option autoImplicit false

/-!
# Evaluated growth client on the actual `2 × 8` square-ice torus

The numerical checks are consequences of the exact transfer trace, not finite
brute-force enumeration.  The final theorem exhibits the nonempty native
realization carrier at this larger transverse size.
-/

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth.Client

open SquareIce.TorusLimit
open SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction
open SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth

/-- Exact number of all actual ice realizations on the `2 × 8` torus. -/
theorem card_all_two_eight :
    Fintype.card (RectIceEnvironment 2 8) = 7074 := by
  have h := card_all_widthTwo 7
  norm_num at h ⊢
  exact h

/-- The normalized `2 × 8` count is the explicit rational `262/243`. -/
theorem normalized_card_two_eight :
    (Fintype.card (RectIceEnvironment 2 8) : ℝ) / (3 : ℝ) ^ 8 = 262 / 243 := by
  rw [card_all_two_eight]
  norm_num

/-- Evaluated instance of the uniform finite-scale exponential enclosure. -/
theorem growth_bounds_two_eight :
    6561 ≤ Fintype.card (RectIceEnvironment 2 8) ∧
      Fintype.card (RectIceEnvironment 2 8) ≤ 26244 := by
  rw [card_all_two_eight]
  norm_num

/-- Nonempty native realization client at transverse size eight. -/
theorem nonempty_two_eight : Nonempty (RectIceEnvironment 2 8) := by
  exact nonempty_rectIceEnvironment 7

end SquareIce.TorusLimit.NativeBalancedWidthTwoGrowth.Client
