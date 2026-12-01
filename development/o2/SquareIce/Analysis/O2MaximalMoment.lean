import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Eighth-moment estimates used in qlow8

We isolate the Jensen estimate for normalized time occupation and the
absorption of the stopped maximal moment. The stopped jump formula,
Doob inequality for the compensated current, and passage through the
actual localization sequence must still be supplied on the walk's
probability space. This module does not assert those stochastic premises.
-/

open scoped BigOperators
open MeasureTheory Set

namespace SquareIce.Analysis.O2MaximalMoment

noncomputable section

/-- For a probability measure (in particular normalized time measure),
Jensen bounds the 8/j moment of the j-th occupation moment. -/
theorem normalized_occupation_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 8)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : Integrable (fun x => f x ^ j) μ)
    (hint8 : Integrable (fun x => f x ^ (8 : ℕ)) μ) :
    (∫ x, f x ^ j ∂μ) ^ (8 / (j : ℝ)) ≤ ∫ x, f x ^ (8 : ℕ) ∂μ := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj8 : (j : ℝ) ≤ 8 := by exact_mod_cast hj'
  have hp : 1 ≤ 8 / (j : ℝ) := (le_div_iff₀ hjr).2 (by simpa using hj8)
  have hpow : (fun x => (f x ^ j) ^ (8 / (j : ℝ))) =ᵐ[μ]
      (fun x => f x ^ (8 : ℕ)) := by
    filter_upwards [hf] with x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have he : (j : ℝ) * (8 / (j : ℝ)) = 8 := by field_simp
    rw [he]
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (f x) 8
  have hint' : Integrable (fun x => (f x ^ j) ^ (8 / (j : ℝ))) μ :=
    hint8.congr hpow.symm
  have ha : ∀ᵐ x ∂μ, f x ^ j ∈ Ici (0 : ℝ) := by
    filter_upwards [hf] with x hx
    exact pow_nonneg hx _
  have h := (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ 8 / (j : ℝ))).continuousOn
    isClosed_Ici ha hint hint'
  exact h.trans_eq (integral_congr_ae hpow)

/-- A uniform elementary Young bound for the seven Taylor terms.
We write the nonnegative occupation moment as b^j, which avoids
fractional powers in the absorption calculation. -/
theorem mixed_power_le (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 8) :
    a ^ (8-j) * b ^ j ≤ a ^ 8 / K + K ^ 8 * b ^ 8 := by
  have hKpos : 0 < K := by linarith
  have hsum : 8-j+j = 8 := Nat.sub_add_cancel hj'
  by_cases hab : a ≤ K*b
  · have h₁ := pow_le_pow_left₀ ha hab (8-j)
    have h₂ : K^(8-j) ≤ K^8 :=
      pow_le_pow_right₀ hK (Nat.sub_le _ _)
    calc
      _ ≤ (K*b)^(8-j)*b^j := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hb _)
      _ = K^(8-j)*b^8 := by rw [mul_pow,mul_assoc,← pow_add,hsum]
      _ ≤ K^8*b^8 := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb _)
      _ ≤ _ := le_add_of_nonneg_left (div_nonneg (pow_nonneg ha _) hKpos.le)
  · have hba : b ≤ a/K :=
      (le_div_iff₀ hKpos).2 (by rw [mul_comm]; exact le_of_lt (lt_of_not_ge hab))
    have h₁ := pow_le_pow_left₀ hb hba j
    have h₂ : K ≤ K^j := by
      simpa only [pow_one] using pow_le_pow_right₀ hK hj
    have hKj : 0 < K^j := pow_pos hKpos _
    calc
      _ ≤ a^(8-j)*(a/K)^j := mul_le_mul_of_nonneg_left h₁ (pow_nonneg ha _)
      _ = a^8/K^j := by rw [div_pow,← mul_div_assoc,← pow_add,hsum]
      _ ≤ a^8/K := div_le_div_of_nonneg_left (pow_nonneg ha _) hKpos h₂
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (pow_nonneg hKpos.le _) (pow_nonneg hb _))

/-- Absorption of the seven stopped Taylor terms. In the application a is
the stopped supremum and b_j is the nonnegative j-th root of I_j.
The input is exactly the estimate after the stopped jump formula and
Doob's inequality. -/
theorem absorb_stopped_eighth_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : α → ℝ) (b : ℕ → α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ j x, 0 ≤ b j x)
    (ha8 : Integrable (fun x => a x ^ (8 : ℕ)) μ)
    (hb8 : ∀ j ∈ Finset.Icc 2 8, Integrable (fun x => b j x ^ (8 : ℕ)) μ)
    (hint : ∀ j ∈ Finset.Icc 2 8,
      Integrable (fun x => a x ^ (8-j) * b j x ^ j) μ)
    (hstop : (∫ x, a x ^ (8 : ℕ) ∂μ) ≤ C *
      ∑ j ∈ Finset.Icc 2 8, ∫ x, a x ^ (8-j) * b j x ^ j ∂μ) :
    (∫ x, a x ^ (8 : ℕ) ∂μ) ≤
      (2*C*(1+14*C)^8) *
        ∑ j ∈ Finset.Icc 2 8, ∫ x, b j x ^ (8 : ℕ) ∂μ := by
  let K : ℝ := 1 + 14*C
  let A : ℝ := ∫ x, a x ^ (8 : ℕ) ∂μ
  let B : ℕ → ℝ := fun j => ∫ x, b j x ^ (8 : ℕ) ∂μ
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hKpos : 0 < K := by linarith
  have hA : 0 ≤ A := integral_nonneg (fun x => pow_nonneg (ha x) _)
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 2 8) :
      (∫ x, a x^(8-j)*b j x^j ∂μ) ≤ A/K + K^8*B j := by
    have hj' := Finset.mem_Icc.mp hj
    have hi : Integrable (fun x => a x^8/K + K^8*b j x^8) μ :=
      (ha8.div_const K).add ((hb8 j hj).const_mul (K^8))
    calc
      _ ≤ ∫ x, a x^8/K+K^8*b j x^8 ∂μ :=
        integral_mono_ae (hint j hj) hi (ae_of_all _ fun x =>
          mixed_power_le (a x) (b j x) K (ha x) (hb j x) hK j
            (by omega) hj'.2)
      _ = _ := by
        change (∫ x, a x^8/K+K^8*b j x^8 ∂μ) =
          (∫ x, a x^8 ∂μ)/K + K^8*(∫ x, b j x^8 ∂μ)
        rw [integral_add (ha8.div_const K) ((hb8 j hj).const_mul (K^8)),
          integral_div,integral_const_mul]
  have hs : (∑ j ∈ Finset.Icc 2 8, ∫ x, a x^(8-j)*b j x^j ∂μ) ≤
      7*(A/K)+K^8*∑ j ∈ Finset.Icc 2 8, B j := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc 2 8, (A/K+K^8*B j) :=
        Finset.sum_le_sum hterm
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_const,nsmul_eq_mul]
        norm_num
  have hsmall : C * (7*(A/K)) ≤ A/2 := by
    have hk : 14*C ≤ K := by dsimp [K]; linarith
    have he : C*(7*(A/K)) = (14*C)*(A/2)/K := by ring
    rw [he,div_le_iff₀ hKpos]
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ A/2)).trans_eq (mul_comm _ _)
  have h := hstop.trans (mul_le_mul_of_nonneg_left hs hC)
  change A ≤ C * (7 * (A / K) + K ^ 8 * ∑ j ∈ Finset.Icc 2 8, B j) at h
  have he : A ≤ 2*C*K^8*∑ j ∈ Finset.Icc 2 8, B j := by
    linarith only [h,hsmall]
  exact he

end

end SquareIce.Analysis.O2MaximalMoment
