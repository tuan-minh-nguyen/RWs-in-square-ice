import SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

set_option autoImplicit false

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer.Client

open SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
open SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer
open SquareIce.TorusLimit.NativeBalancedTwoRowExact
open SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

noncomputable section

/-- Exact charge polynomial on the actual `2 × 2` torus. -/
theorem chargePartition_two :
    chargePartition 1 = 4 + 10 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 4 := by
  rw [chargePartition_eq_trace, widthTwoTransfer_trace_pow]
  dsimp [D]
  ring

/-- Independently recovered balanced cardinality on the actual `2 × 2` torus. -/
theorem card_balanced_two_two :
    Fintype.card (RectBalancedEnvironment 2 2) = 10 := by
  have h := coeff_chargePartition 1
  rw [chargePartition_two] at h
  norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_X_pow] at h
  exact_mod_cast h.symm

/-- Exact charge polynomial on the larger-transverse actual `2 × 4` torus. -/
theorem chargePartition_four :
    chargePartition 3 = 4 + 28 * Polynomial.X ^ 2 + 50 * Polynomial.X ^ 4 +
      28 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 8 := by
  rw [chargePartition_eq_trace, widthTwoTransfer_trace_pow]
  dsimp [D]
  ring

/-- The larger-transverse balanced cardinality is exactly `50`, not `100`: the
seam prevents arbitrary stacking of two balanced two-row configurations. -/
theorem card_balanced_two_four :
    Fintype.card (RectBalancedEnvironment 2 4) = 50 := by
  have h := coeff_chargePartition 3
  rw [chargePartition_four] at h
  norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_X_pow] at h
  exact_mod_cast h.symm

/-- Exact charge polynomial on the actual `2 × 6` torus. -/
theorem chargePartition_six :
    chargePartition 5 = 4 + 54 * Polynomial.X ^ 2 + 210 * Polynomial.X ^ 4 +
      322 * Polynomial.X ^ 6 + 210 * Polynomial.X ^ 8 + 54 * Polynomial.X ^ 10 +
      4 * Polynomial.X ^ 12 := by
  rw [chargePartition_eq_trace, widthTwoTransfer_trace_pow]
  dsimp [D]
  ring

/-- Exact balanced cardinality on the actual `2 × 6` torus. -/
theorem card_balanced_two_six :
    Fintype.card (RectBalancedEnvironment 2 6) = 322 := by
  have h := coeff_chargePartition 5
  rw [chargePartition_six] at h
  norm_num [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_X_pow] at h
  exact_mod_cast h.symm


/-- Exact nonzero balanced probability on the actual `2 × 2` torus. -/
theorem rectBalancedProbability_two_two :
    rectBalancedProbability 2 2 = 5 / 9 := by
  rw [rectBalancedProbability_eq_card, card_balanced_two_two, card_all_widthTwo 1]
  norm_num

/-- Exact larger-transverse probability `25/57 < 1/2`. -/
theorem rectBalancedProbability_two_four :
    rectBalancedProbability 2 4 = 25 / 57 := by
  rw [rectBalancedProbability_eq_card, card_balanced_two_four, card_all_widthTwo 3]
  norm_num

/-- Exact larger-transverse probability `161/429`. -/
theorem rectBalancedProbability_two_six :
    rectBalancedProbability 2 6 = 161 / 429 := by
  rw [rectBalancedProbability_eq_card, card_balanced_two_six, card_all_widthTwo 5]
  norm_num

/-- Evaluated instance of the uniform transverse obstruction at size four. -/
theorem two_four_obstruction_client : rectBalancedProbability 2 4 < 1 / 2 := by
  rw [rectBalancedProbability_two_four]
  norm_num

/-- Evaluated instance of the uniform transverse obstruction at size six. -/
theorem two_six_obstruction_client : rectBalancedProbability 2 6 < 1 / 2 := by
  rw [rectBalancedProbability_two_six]
  norm_num

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer.Client
