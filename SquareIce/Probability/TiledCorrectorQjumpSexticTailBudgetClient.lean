/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorQjumpSexticTailBudget

/-!
# Explicit nonzero clients for the sextic scale threshold

A second real-valued scale pair uses one more power of polynomial radius
decay.  It satisfies the `k=2` hypotheses against the same amplitude
`sqrt(n+1)`, and its scale summand is exactly `(n+1)⁻³`.  The exported Basel
budget therefore applies to a genuinely nonzero sequence.  Two evaluations
of the saturated `k=1` sequence distinguish its harmonic summands explicitly.
These remain scale clients, not constructed cells or changing fields.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk

noncomputable section

/-- Radius with two additional polynomial decay factors beyond the saturated
`k=1` example. -/
noncomputable def summableSexticRadius (n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) / ((n : ℝ) + 1) ^ 3

private lemma summableSexticRadius_sq_div (n : ℕ) :
    summableSexticRadius n ^ 2 / (2 : ℝ) ^ n =
      1 / ((n : ℝ) + 1) ^ 6 := by
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hT0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hx : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [summableSexticRadius, div_pow, Real.sq_sqrt hT]
  field_simp

/-- The strengthened radius satisfies the `k=2` paper-radius hypothesis for
the saturated amplitude, with unit constants. -/
theorem summableSexticRadius_decay_k_two (n : ℕ) :
    summableSexticRadius n ^ 2 / (2 : ℝ) ^ n ≤
      1 * (saturatedSexticAmplitude n ^ (2 * (2 + 3)))⁻¹ := by
  rw [summableSexticRadius_sq_div]
  norm_num only [Nat.reduceAdd, mul_one]
  rw [show saturatedSexticAmplitude n ^ 10 =
    ((n : ℝ) + 1) ^ 5 by
      calc
        saturatedSexticAmplitude n ^ 10 =
            (saturatedSexticAmplitude n ^ 2) ^ 5 := by ring
        _ = ((n : ℝ) + 1) ^ 5 := by rw [saturatedSexticAmplitude_sq]]
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpow : ((n : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1) ^ 6 :=
    pow_le_pow_right₀ hx (by omega)
  have h := one_div_le_one_div_of_le
    (by positivity : 0 < ((n : ℝ) + 1) ^ 5) hpow
  simpa only [one_div, one_mul] using h

/-- The nonzero summand is exactly the cubic shifted p-series. -/
theorem summableSexticScaleTerm_eq_inv_cube (n : ℕ) :
    summableSexticRadius n ^ 2 * saturatedSexticAmplitude n ^ 6 /
      (2 : ℝ) ^ n = 1 / ((n : ℝ) + 1) ^ 3 := by
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hT0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hx : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [summableSexticRadius, div_pow, Real.sq_sqrt hT]
  rw [show saturatedSexticAmplitude n ^ 6 =
    ((n : ℝ) + 1) ^ 3 by
      calc
        saturatedSexticAmplitude n ^ 6 =
            (saturatedSexticAmplitude n ^ 2) ^ 3 := by ring
        _ = ((n : ℝ) + 1) ^ 3 := by rw [saturatedSexticAmplitude_sq]]
  field_simp

/-- The explicit `k=2` client is summable and inherits the total Basel bound
from the sextic scale-tail theorem. -/
theorem summable_and_tsum_summableSexticScaleTerm_le_pi_sq :
    Summable (fun n : ℕ => summableSexticRadius n ^ 2 *
      saturatedSexticAmplitude n ^ 6 / (2 : ℝ) ^ n) ∧
    (∑' n : ℕ, summableSexticRadius n ^ 2 *
      saturatedSexticAmplitude n ^ 6 / (2 : ℝ) ^ n) ≤ Real.pi ^ 2 / 6 := by
  have h := summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
    summableSexticRadius saturatedSexticAmplitude 1 1 2 (by omega)
    (by norm_num) (by norm_num) saturatedSexticAmplitude_pos
    summableSexticRadius_decay_k_two saturatedSexticAmplitude_growth 0
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero, pow_two, one_div, inv_one, one_mul] using h

/-- First nontrivial saturated evaluation: its scale term is `1/2`. -/
theorem saturatedSexticScaleTerm_one_client :
    saturatedSexticRadius 1 ^ 2 * saturatedSexticAmplitude 1 ^ 6 /
      (2 : ℝ) ^ (1 : ℕ) = 1 / 2 := by
  rw [saturatedSexticScaleTerm_eq_harmonic]
  norm_num

/-- The following saturated evaluation is `1/3`, not zero. -/
theorem saturatedSexticScaleTerm_two_client :
    saturatedSexticRadius 2 ^ 2 * saturatedSexticAmplitude 2 ^ 6 /
      (2 : ℝ) ^ (2 : ℕ) = 1 / 3 := by
  rw [saturatedSexticScaleTerm_eq_harmonic]
  norm_num

end
end SquareIce.FullPlaneWalk
