/-
Exact balanced-sector probability on the native rectangular N × 2 square-ice law.

This is a genuinely size-indexed finite-volume computation.  It does not supply
a size-uniform family in the transverse direction, the arbitrary rectangular
limit, a diagonal slice family, or any external DKKLM input.
-/
import SquareIce.TorusLimit.NativeBalancedTwoRowUnbalanced

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedTwoRowExact

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate

noncomputable section

/-- The exact equivalence on native balanced rectangular root states. -/
def rectBalancedEnvironmentArrowEquiv (n : ℕ) :
    RectBalancedEnvironment (n + 1) 2 ≃
      {ω : TwoRowEnvironment (n + 1) // TwoRowBalanced ω.1} := by
  let e := rectIceEnvironmentArrowEquiv n 1
  exact Equiv.subtypeEquiv e (fun ω => by
    have h := twoRowBalanced_iff (e ω)
    simpa only [e, Equiv.symm_apply_apply] using h.symm)

/-- Exact total cardinality on the actual native rectangular carrier. -/
theorem card_rectIceEnvironment_twoRow (n : ℕ) :
    Fintype.card (RectIceEnvironment (n + 1) 2) =
      3 ^ (n + 1) + 2 ^ (n + 2) + 1 := by
  rw [Fintype.card_congr (rectIceEnvironmentArrowEquiv n 1), card_all_twoRow]

/-- Exact balanced cardinality on the actual native rectangular carrier. -/
theorem card_rectBalancedEnvironment_twoRow (n : ℕ) :
    Fintype.card (RectBalancedEnvironment (n + 1) 2) = 3 ^ (n + 1) + 1 := by
  rw [Fintype.card_congr (rectBalancedEnvironmentArrowEquiv n),
    card_balanced_twoRow]

/-- Exact probability of balancedness under the literal uniform rectangular law. -/
theorem rectBalancedProbability_twoRow (n : ℕ) :
    rectBalancedProbability (n + 1) 2 =
      ((3 ^ (n + 1) + 1 : ℕ) : ℝ) /
        ((3 ^ (n + 1) + 2 ^ (n + 2) + 1 : ℕ) : ℝ) := by
  rw [rectBalancedProbability_eq_card, card_rectBalancedEnvironment_twoRow,
    card_rectIceEnvironment_twoRow]

/-- Explicit size-indexed lower bound on the actual nonvanishing balanced mass.
The complementary unbalanced fraction is at most `2*(2/3)^N`. -/
theorem rectBalancedProbability_twoRow_lower_bound (n : ℕ) :
    1 - 2 * (2 / 3 : ℝ) ^ (n + 1) ≤ rectBalancedProbability (n + 1) 2 := by
  let x : ℝ := (2 / 3 : ℝ) ^ (n + 1)
  let A : ℝ := 3 ^ (n + 1)
  let B : ℝ := 2 ^ (n + 1 + 1)
  let D : ℝ := A + B + 1
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hAD : A ≤ D := by dsimp [D]; linarith
  have hD : 0 < D := lt_of_lt_of_le hA hAD
  have hformula : rectBalancedProbability (n + 1) 2 = (A + 1) / D := by
    rw [rectBalancedProbability_twoRow]
    dsimp [A, B, D]
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hcompl : 1 - (A + 1) / D = B / D := by
    field_simp
    ring
  have hBA : B / A = 2 * x := by
    dsimp [A, B, x]
    rw [div_pow, pow_succ]
    field_simp
  have hfrac : B / D ≤ 2 * x := by
    exact (div_le_div_of_nonneg_left hB0 hA hAD).trans_eq hBA
  change 1 - 2 * x ≤ rectBalancedProbability (n + 1) 2
  calc
    1 - 2 * x ≤ 1 - B / D := sub_le_sub_left hfrac 1
    _ = (A + 1) / D := by linarith
    _ = rectBalancedProbability (n + 1) 2 := hformula.symm

/-- The exact balanced probability tends to one along all two-row rectangles. -/
theorem tendsto_rectBalancedProbability_twoRow :
    Tendsto (fun n => rectBalancedProbability (n + 1) 2) atTop (𝓝 1) := by
  have hx0 : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hx : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat 1).2 hx0
  have hlower : Tendsto (fun n : ℕ => 1 - 2 * (2 / 3 : ℝ) ^ (n + 1))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hx.const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    rectBalancedProbability_twoRow_lower_bound
    (fun n => measureReal_le_one)

/-- Actual two-torus probability, agreeing with the existing independent computation. -/
theorem rectBalancedProbability_two : rectBalancedProbability 2 2 = 5 / 9 := by
  rw [rectBalancedProbability_twoRow 1]
  norm_num

/-- Actual `3 × 2` probability, a genuinely larger finite-volume client. -/
theorem rectBalancedProbability_three_two : rectBalancedProbability 3 2 = 7 / 11 := by
  rw [rectBalancedProbability_twoRow 2]
  norm_num

/-- Actual `4 × 2` probability, with a nonzero unbalanced remainder `16/114`. -/
theorem rectBalancedProbability_four_two : rectBalancedProbability 4 2 = 41 / 57 := by
  rw [rectBalancedProbability_twoRow 3]
  norm_num

/-- Evaluated lower-bound client at `4 × 2`: the general estimate is nontrivial. -/
theorem four_two_lower_bound_client :
    (13 / 27 : ℝ) ≤ rectBalancedProbability 4 2 := by
  have h := rectBalancedProbability_twoRow_lower_bound 3
  norm_num at h ⊢
  linarith

end

end SquareIce.TorusLimit.NativeBalancedTwoRowExact
