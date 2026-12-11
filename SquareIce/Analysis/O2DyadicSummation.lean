import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# O2: summation of dyadic first-difference and low-frequency bounds

For the manuscript's exponent a₀ we may take a positive integer, since the
averaging construction permits an arbitrarily large exponent. The bounds
below preserve that integer exponent in the polynomial factor. In the
low-frequency estimate K is the number of indices before the splitting
index, and the hypothesis at N+K is the scalar threshold to be checked
from the chosen time-dependent splitting index.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.Analysis.O2DyadicSummation

noncomputable section

def dyadicRate (a n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ a * (1 / 2 : ℝ) ^ n

lemma dyadicRate_nonneg (a n : ℕ) : 0 ≤ dyadicRate a n := by
  unfold dyadicRate
  positivity

theorem summable_dyadicRate (a : ℕ) : Summable (dyadicRate a) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ a * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one a (by norm_num)
  have hs := (summable_nat_add_iff (f := fun n : ℕ =>
    (n : ℝ) ^ a * (1 / 2 : ℝ) ^ n) 1).2 h
  apply (hs.mul_left (2 : ℝ)).congr
  intro n
  simp only [dyadicRate, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- A shifted polynomial factor can be separated without worsening its
exponent. This is the uniform bound on all tail indices. -/
theorem dyadicRate_add_le (a n k : ℕ) :
    dyadicRate a (n + k) ≤ dyadicRate a n * dyadicRate a k := by
  have hbase : (n : ℝ) + k + 1 ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
      (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + k + 1) hbase a
  unfold dyadicRate
  push_cast
  rw [mul_pow] at hp
  rw [pow_add]
  calc
    _ ≤ (((n : ℝ) + 1) ^ a * ((k : ℝ) + 1) ^ a) *
        ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

/-- The exact summable constant in the shifted dyadic estimates. -/
def dyadicRateSum (a : ℕ) : ℝ := ∑' k, dyadicRate a k

lemma dyadicRateSum_nonneg (a : ℕ) : 0 ≤ dyadicRateSum a :=
  tsum_nonneg (dyadicRate_nonneg a)

theorem tsum_dyadicRate_tail_le (a N : ℕ) :
    (∑' k : ℕ, dyadicRate a (N + k)) ≤ dyadicRate a N * dyadicRateSum a := by
  have hs : Summable (fun k : ℕ => dyadicRate a (N + k)) := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff (f := dyadicRate a) N).2 (summable_dyadicRate a)
  calc
    _ ≤ ∑' k : ℕ, dyadicRate a N * dyadicRate a k :=
      Summable.tsum_le_tsum (dyadicRate_add_le a N) hs
        ((summable_dyadicRate a).mul_left _)
    _ = _ := by rw [tsum_mul_left, dyadicRateSum]

/-- Absolute convergence and the sharp shifted rate for the sum of the
regularized drift sources, or for their first differences. -/
theorem summable_and_norm_tsum_le_dyadicRate
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a N : ℕ) (C : ℝ) (hC : 0 ≤ C) (u : ℕ → E)
    (hu : ∀ k, ‖u k‖ ≤ C * dyadicRate a (N + k)) :
    Summable u ∧ ‖∑' k, u k‖ ≤ C * dyadicRate a N * dyadicRateSum a := by
  have hr : Summable (fun k : ℕ => dyadicRate a (N + k)) := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff (f := dyadicRate a) N).2 (summable_dyadicRate a)
  have hm := hr.mul_left C
  have hn : Summable (fun k : ℕ => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hu hm
  refine ⟨Summable.of_norm_bounded hm hu, ?_⟩
  calc
    _ ≤ ∑' k, ‖u k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, C * dyadicRate a (N + k) := Summable.tsum_le_tsum hu hn hm
    _ = C * ∑' k, dyadicRate a (N + k) := by rw [tsum_mul_left]
    _ ≤ C * (dyadicRate a N * dyadicRateSum a) :=
      mul_le_mul_of_nonneg_left (tsum_dyadicRate_tail_le a N) hC
    _ = _ := by ring

/-- Summation of the two competing low-frequency estimates. The first K
terms cost at most C each, while all subsequent terms have a uniform
summable majorant. This applies independently to the gradient and to the
scalar corrector (with C multiplied by sqrt T for the latter). -/
theorem summable_and_norm_tsum_le_min_dyadicRate
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a N K : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (u : ℕ → E)
    (hu : ∀ k, ‖u k‖ ≤ C * min 1 (A * dyadicRate a (N + k)))
    (hthreshold : A * dyadicRate a (N + K) ≤ 1) :
    Summable u ∧ ‖∑' k, u k‖ ≤ C * ((K : ℝ) + dyadicRateSum a) := by
  have hsmall (k : ℕ) : ‖u k‖ ≤ (C * A) * dyadicRate a (N + k) := by
    calc
      _ ≤ C * min 1 (A * dyadicRate a (N + k)) := hu k
      _ ≤ C * (A * dyadicRate a (N + k)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ = _ := by ring
  have hs := (summable_and_norm_tsum_le_dyadicRate a N (C * A)
    (mul_nonneg hC hA) u hsmall).1
  have hprefix (k : ℕ) : ‖u k‖ ≤ C := by
    calc
      _ ≤ C * min 1 (A * dyadicRate a (N + k)) := hu k
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
      _ = _ := mul_one _
  have htail (k : ℕ) : ‖u (K + k)‖ ≤ C * dyadicRate a k := by
    calc
      _ ≤ (C * A) * dyadicRate a (N + (K + k)) := hsmall (K + k)
      _ = (C * A) * dyadicRate a (N + K + k) := by rw [Nat.add_assoc]
      _ ≤ (C * A) * (dyadicRate a (N + K) * dyadicRate a k) :=
        mul_le_mul_of_nonneg_left (dyadicRate_add_le a (N + K) k) (mul_nonneg hC hA)
      _ = C * ((A * dyadicRate a (N + K)) * dyadicRate a k) := by ring
      _ ≤ C * (1 * dyadicRate a k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hthreshold (dyadicRate_nonneg a k)) hC
      _ = _ := by rw [one_mul]
  have hb := (summable_and_norm_tsum_le_dyadicRate a 0 C hC
    (fun k => u (K + k)) (fun k => by simpa only [zero_add] using htail k)).2
  have hzero : dyadicRate a 0 = 1 := by simp [dyadicRate]
  rw [hzero, mul_one] at hb
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add K]
  calc
    _ ≤ ‖∑ k ∈ Finset.range K, u k‖ + ‖∑' k, u (k + K)‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.range K, ‖u k‖) + C * dyadicRateSum a := by
      apply add_le_add (norm_sum_le _ _)
      simpa only [Nat.add_comm] using hb
    _ ≤ (∑ _k ∈ Finset.range K, C) + C * dyadicRateSum a :=
      add_le_add (Finset.sum_le_sum fun k _ => hprefix k) le_rfl
    _ = _ := by simp [nsmul_eq_mul]; ring

end

end SquareIce.Analysis.O2DyadicSummation

namespace SquareIce.Analysis.O2ActualBandLowFrequency

open Filter O2DyadicSummation

noncomputable section

/-- The exact normalized sampling radius prescribed by celreg. -/
def averagingRadius (a j : ℕ) : ℝ := (dyadicRate a j)⁻¹

lemma dyadicRate_pos (a j : ℕ) : 0 < dyadicRate a j := by
  unfold dyadicRate
  positivity

lemma averagingRadius_eq (a j : ℕ) :
    averagingRadius a j = (2:ℝ)^j / ((j:ℝ)+1)^a := by
  unfold averagingRadius dyadicRate
  rw [one_div,inv_pow]
  field_simp

theorem eventually_averagingRadius_ge_one (a : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, 1 ≤ averagingRadius a j := by
  have h := (summable_dyadicRate a).tendsto_atTop_zero
  have he : ∀ᶠ j in atTop, dyadicRate a j < 1 :=
    (tendsto_order.1 h).2 1 zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun j hj => ?_⟩
  unfold averagingRadius
  exact (one_le_inv₀ (dyadicRate_pos a j)).2 (hN j hj).le

end
end SquareIce.Analysis.O2ActualBandLowFrequency
