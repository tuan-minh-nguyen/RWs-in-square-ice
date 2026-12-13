import SquareIce.Analysis.SpectralEstimates.LowFrequencyAssembly
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! Explicit choice of the logarithmic splitting index and the uniform shifted tail. -/

open scoped BigOperators Topology
open Filter

namespace SquareIce.Analysis.O2LowFrequencyAssembly

open SquareIce.Analysis.O2DyadicSummation

noncomputable section

/-- Choice of the splitting index at the manuscript's time scale.
The explicit large-time condition is automatic since log T tends to
infinity. The bound on J-N retains the cancellation of the initial
dyadic index; bounding J alone would lose the required logarithmic rate. -/
theorem exists_logarithmic_splitting_index (a N : ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hlarge : ((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤
      (1 + Real.log T)^2) :
    ∃ J : ℕ, Real.sqrt T * dyadicRate a J ≤ 1 ∧
      ((J - N : ℕ) : ℝ) ≤
        1 + (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
          (a + 2 : ℕ) * Real.log (1 + Real.log T)) / Real.log 2 := by
  let L : ℝ := 1 + Real.log T
  let B : ℝ := (a + 3 : ℕ) / Real.log 2 + 2
  let X : ℝ := Real.sqrt T * L ^ (a + 2)
  let q : ℝ := Real.log X / Real.log 2
  let J : ℕ := ⌈q⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hT]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : 1 ≤ X := by
    dsimp [X]
    have hs : 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hT
    exact one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL)
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg hX) hlog2.le
  have hceil : q ≤ (J : ℝ) := Nat.le_ceil q
  have hceil' : (J : ℝ) < q + 1 := Nat.ceil_lt_add_one hq
  have hqeq : q = (Real.log (Real.sqrt T) + (a + 2 : ℕ) * Real.log L) /
      Real.log 2 := by
    unfold q X
    rw [Real.log_mul (Real.sqrt_pos.2 ht).ne' (pow_pos hLp _).ne',
      Real.log_pow]
  have hlogL : Real.log L ≤ L := by
    linarith [Real.log_le_sub_one_of_pos hLp]
  have hlogT : Real.log (Real.sqrt T) ≤ L := by
    rw [Real.log_sqrt ht.le]
    dsimp [L]
    linarith [Real.log_nonneg hT]
  have hqB : q ≤ ((a + 3 : ℕ) : ℝ) / Real.log 2 * L := by
    rw [hqeq,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    push_cast
    nlinarith only [hlogT,mul_le_mul_of_nonneg_left hlogL
      (show 0 ≤ (a : ℝ) + 2 by positivity)]
  have hJB : (J : ℝ) + 1 ≤ B * L := by
    dsimp [B]
    nlinarith only [hqB,hceil',hL]
  have hpow : X ≤ (2 : ℝ)^J := by
    apply (Real.log_le_log_iff hXp (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).1 hceil
  refine ⟨J,splitting_threshold a J T L B ht.le hLp (by positivity)
    hJB hpow hlarge, ?_⟩
  have hdiff : q - (N : ℝ) =
      (Real.log (Real.sqrt T / (2 : ℝ)^N) +
        (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
    rw [hqeq,Real.log_div (Real.sqrt_pos.2 ht).ne' (by positivity : (2:ℝ)^N ≠ 0),
      Real.log_pow]
    field_simp
    ring
  have hright : 0 ≤ 1 +
      (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
        (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
    have h := Real.log_nonneg hL
    positivity
  by_cases hNJ : N ≤ J
  · rw [Nat.cast_sub hNJ]
    have hdiff' : q - (N : ℝ) ≤
        (max 0 (Real.log (Real.sqrt T / (2 : ℝ)^N)) +
          (a + 2 : ℕ) * Real.log L) / Real.log 2 := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right (add_le_add (le_max_right _ _) le_rfl) hlog2.le
    change (J : ℝ) - N ≤ _
    dsimp only [L] at hdiff'
    linarith only [hceil',hdiff']
  · rw [Nat.sub_eq_zero_of_le (by omega : J ≤ N),Nat.cast_zero]
    exact hright

/-- If the starting index exceeds the splitting index, the summable
tail is still uniformly bounded. This avoids an unnecessary monotonicity
assumption on the polynomial times geometric sequence. -/
theorem summable_min_from_logarithmic_split
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a N J : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (u : ℕ → E) (hu : ∀ k, ‖u k‖ ≤ C * min 1 (A * dyadicRate a (N+k)))
    (hJ : A * dyadicRate a J ≤ 1) :
    Summable u ∧ ‖∑' k, u k‖ ≤
      C * (((J-N : ℕ) : ℝ) + dyadicRateSum a + dyadicRateSum a ^ 2) := by
  have hD := dyadicRateSum_nonneg a
  by_cases hNJ : N ≤ J
  · have h := summable_and_norm_tsum_le_min_dyadicRate a N (J-N) A C hA hC u hu
      (by rwa [Nat.add_sub_of_le hNJ])
    refine ⟨h.1,h.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC
  · have hN : J ≤ N := by omega
    have hrate : dyadicRate a N ≤ dyadicRate a J * dyadicRateSum a := by
      have hb := dyadicRate_add_le a J (N-J)
      rw [Nat.add_sub_of_le hN] at hb
      have ht : dyadicRate a (N-J) ≤ dyadicRateSum a :=
        (summable_dyadicRate a).le_tsum (N-J) (fun k _ => dyadicRate_nonneg a k)
      exact hb.trans (mul_le_mul_of_nonneg_left ht (dyadicRate_nonneg a J))
    have hsmall (k : ℕ) : ‖u k‖ ≤ (C*A)*dyadicRate a (N+k) := by
      calc
        _ ≤ C*min 1 (A*dyadicRate a (N+k)) := hu k
        _ ≤ C*(A*dyadicRate a (N+k)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC
        _ = _ := by ring
    have hs := summable_and_norm_tsum_le_dyadicRate a N (C*A)
      (mul_nonneg hC hA) u hsmall
    refine ⟨hs.1,hs.2.trans ?_⟩
    calc
      _ ≤ (C*A)*(dyadicRate a J*dyadicRateSum a)*dyadicRateSum a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate (mul_nonneg hC hA)) hD
      _ = C*(A*dyadicRate a J)*(dyadicRateSum a)^2 := by ring
      _ ≤ C*1*(dyadicRateSum a)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hC) (sq_nonneg _)
      _ ≤ _ := by
        rw [Nat.sub_eq_zero_of_le hN,Nat.cast_zero,zero_add,mul_one]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hC


end

end SquareIce.Analysis.O2LowFrequencyAssembly
