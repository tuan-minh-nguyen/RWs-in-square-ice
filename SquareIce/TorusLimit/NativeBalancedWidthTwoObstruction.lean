import SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer

set_option autoImplicit false

/-!
# Exact larger-transverse balanced counts on width two

This file evaluates the middle coefficient of the closed marked trace.  The
result is a finite-volume transverse-rate statement on the actual rectangular
carrier; it is not a uniform all-rectangle realization estimate.
-/

open scoped BigOperators Polynomial
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction

open SquareIce.TorusLimit.NativeBalancedWidthTwoCharge
open SquareIce.TorusLimit.NativeBalancedWidthTwoTransfer
open SquareIce.TorusLimit.NativeBalancedTwoRowExact

noncomputable section

/-- Expansion of a diagonal power into even monomials. -/
theorem D_pow_eq_sum (r : ℕ) : D ^ r = ∑ k ∈ Finset.range (r + 1),
    Polynomial.X ^ (2 * k) * (Nat.choose r k : Polynomial ℤ) := by
  rw [D, add_comm 1 (Polynomial.X ^ 2), add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  simp [pow_mul]

/-- A diagonal power has the expected central coefficient, and zero outside
its support. -/
theorem coeff_D_pow_two_mul (r j : ℕ) :
    (D ^ r).coeff (2 * j) = if j ≤ r then (Nat.choose r j : ℤ) else 0 := by
  rw [D_pow_eq_sum, Polynomial.finsetSum_coeff]
  by_cases hjr : j ≤ r
  · rw [if_pos hjr, Finset.sum_eq_single j]
    · simp [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    · intro k hk hkj
      simp only [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      have hk2 : 2 * j ≠ 2 * k := by omega
      simp [hk2]
    · simp [hjr]
  · rw [if_neg hjr]
    apply Finset.sum_eq_zero
    intro k hk
    have hkr : k ≤ r := by simpa using Finset.mem_range.mp hk
    have hkj : j ≠ k := by omega
    simp [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow, show 2 * j ≠ 2 * k by omega]

/-- Diagonal powers have no odd monomials. -/
theorem coeff_D_pow_odd {r n : ℕ} (hn : Odd n) : (D ^ r).coeff n = 0 := by
  rw [D_pow_eq_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have hne : n ≠ 2 * k := by
    rcases hn with ⟨a, ha⟩
    omega
  simp [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow, hne]

/-- Coefficient of a diagonal power against one monomial, multiplied by a
binomial weight, in the binomial expansion of `(D+X)^(2m)`. -/
theorem coeff_D_mul_X_term (m j : ℕ) (hjm : j ≤ m) :
    (D ^ (2 * j) * Polynomial.X ^ (2 * m - 2 * j) *
      (Nat.choose (2 * m) (2 * j) : Polynomial ℤ)).coeff (2 * m) =
      (Nat.choose (2 * m) (2 * j) : ℤ) * Nat.choose (2 * j) j := by
  have hle : 2 * j ≤ 2 * m := by omega
  have hsub : 2 * m - (2 * m - 2 * j) = 2 * j := by omega
  rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_X_pow',
    if_pos (Nat.sub_le _ _), hsub, coeff_D_pow_two_mul, if_pos (show j ≤ 2 * j by omega)]
  ring

/-- Exact contribution of the plus-`X` power. -/
theorem coeff_D_add_X_pow (m : ℕ) : ((D + Polynomial.X) ^ (2 * m)).coeff (2 * m) =
    ∑ j ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * j) : ℤ) * Nat.choose (2 * j) j := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  let F : ℕ → ℤ := fun r =>
    (D ^ r * Polynomial.X ^ (2 * m - r) * (Nat.choose (2 * m) r : Polynomial ℤ)).coeff
      (2 * m)
  change (∑ r ∈ Finset.range (2 * m + 1), F r) = _
  have hfilter : (∑ r ∈ (Finset.range (2 * m + 1)).filter Even, F r) =
      ∑ r ∈ Finset.range (2 * m + 1), F r := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hrn
    have hne : ¬ Even r := fun he => hrn (Finset.mem_filter.mpr ⟨hr, he⟩)
    have hodd : Odd r := Nat.not_even_iff_odd.mp hne
    have hsub : 2 * m - (2 * m - r) = r := by
      have := Finset.mem_range.mp hr
      omega
    dsimp [F]
    rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_X_pow',
      if_pos (Nat.sub_le _ _), hsub, coeff_D_pow_odd hodd]
    simp
  rw [← hfilter]
  refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hle := Finset.mem_range.mp hr'.1
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    have ha2 := Nat.two_mul_div_two_of_even ea
    have hb2 := Nat.two_mul_div_two_of_even eb
    omega
  · intro j hj
    have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
    refine ⟨2 * j, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
    · omega
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    obtain ⟨j, hj⟩ := hr'.2
    have hle := Finset.mem_range.mp hr'.1
    have hjj : j + j = 2 * j := by omega
    rw [hj, hjj]
    have hdiv : 2 * j / 2 = j := by omega
    rw [hdiv]
    exact coeff_D_mul_X_term m j (by omega)

/-- The minus-`X` power has the same middle coefficient. -/
theorem coeff_D_sub_X_pow (m : ℕ) : ((D - Polynomial.X) ^ (2 * m)).coeff (2 * m) =
    ∑ j ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * j) : ℤ) * Nat.choose (2 * j) j := by
  have hsum : ((D - Polynomial.X) ^ (2 * m)).coeff (2 * m) =
      ((D + Polynomial.X) ^ (2 * m)).coeff (2 * m) := by
    rw [sub_eq_add_neg, add_pow, add_pow, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro r hr
    have hle : r ≤ 2 * m := by
      have := Finset.mem_range.mp hr
      omega
    have hsub : 2 * m - (2 * m - r) = r := by omega
    by_cases he : Even r
    · have hq : Even (2 * m - r) := by
        rw [Nat.even_sub hle]
        have he2 : Even (2 * m) := ⟨m, by omega⟩
        exact Iff.intro (fun _ => he) (fun _ => he2)
      rw [hq.neg_pow]
    · have ho : Odd r := Nat.not_even_iff_odd.mp he
      have hz : (D ^ r * Polynomial.X ^ (2 * m - r) *
          (Nat.choose (2 * m) r : Polynomial ℤ)).coeff (2 * m) = 0 := by
        rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_X_pow',
          if_pos (Nat.sub_le _ _), hsub, coeff_D_pow_odd ho]
        simp
      by_cases hq : Even (2 * m - r)
      · rw [hq.neg_pow, hz]
      · have hqo : Odd (2 * m - r) := Nat.not_even_iff_odd.mp hq
        rw [hqo.neg_pow, mul_neg, neg_mul, Polynomial.coeff_neg, hz, neg_zero]
  exact hsum.trans (coeff_D_add_X_pow m)

/-- Reindex the even part of a range of length `2m+1`. -/
theorem sum_range_even_two_mul (m : ℕ) (F : ℕ → ℤ) :
    (∑ r ∈ (Finset.range (2 * m + 1)).filter Even, F r) =
      ∑ j ∈ Finset.range (m + 1), F (2 * j) := by
  refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hle := Finset.mem_range.mp hr'.1
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    have ea := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2
    have ha2 := Nat.two_mul_div_two_of_even ea
    have hb2 := Nat.two_mul_div_two_of_even eb
    omega
  · intro j hj
    have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
    refine ⟨2 * j, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
    · omega
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    obtain ⟨j, hj⟩ := hr'.2
    have hjj : j + j = 2 * j := by omega
    rw [hj, hjj]
    have hdiv : 2 * j / 2 = j := by omega
    rw [hdiv]

/-- Pointwise checkerboard cancellation for an even total exponent. -/
theorem sum_add_alternating_eq_two_even (m : ℕ) (F : ℕ → ℤ) :
    (∑ r ∈ Finset.range (2 * m + 1), F r) +
        (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ (2 * m - r) * F r) =
      2 * ∑ r ∈ (Finset.range (2 * m + 1)).filter Even, F r := by
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hle : r ≤ 2 * m := by
    have := Finset.mem_range.mp hr
    omega
  by_cases he : Even r
  · have hqe : Even (2 * m - r) := by
      rw [Nat.even_sub hle]
      have he2 : Even (2 * m) := ⟨m, by omega⟩
      exact Iff.intro (fun _ => he) (fun _ => he2)
    rw [hqe.neg_one_pow]
    simp only [one_mul, he, if_true]
    ring
  · have ho : Odd r := Nat.not_even_iff_odd.mp he
    have hqo : Odd (2 * m - r) := by
      apply Nat.not_even_iff_odd.mp
      intro hqe
      apply he
      have he2 : Even (2 * m) := ⟨m, by omega⟩
      exact ((Nat.even_sub hle).1 hqe).1 he2
    simp [he, hqo.neg_one_pow]

/-- Weighted even binomial sum, with physical integer coefficients. -/
theorem two_mul_even_choose_binomial (m : ℕ) :
    2 * ∑ j ∈ Finset.range (m + 1),
      Nat.choose (2 * m) (2 * j) * 2 ^ (2 * j) = 3 ^ (2 * m) + 1 := by
  let F : ℕ → ℤ := fun r => (Nat.choose (2 * m) r : ℤ) * 2 ^ r
  have hp : (∑ r ∈ Finset.range (2 * m + 1), F r) = (3 : ℤ) ^ (2 * m) := by
    calc
      (∑ r ∈ Finset.range (2 * m + 1), F r) = (2 + 1 : ℤ) ^ (2 * m) := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro r hr
        simp [F]
        ring
      _ = (3 : ℤ) ^ (2 * m) := by norm_num
  have ha : (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ (2 * m - r) * F r) = 1 := by
    calc
      (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ (2 * m - r) * F r) =
          (2 + (-1) : ℤ) ^ (2 * m) := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro r hr
        simp [F]
        ring
      _ = 1 := by norm_num
  have h := sum_add_alternating_eq_two_even m F
  rw [hp, ha, sum_range_even_two_mul] at h
  dsimp [F] at h
  exact_mod_cast h.symm

/-- A positive central coefficient is at most half the corresponding power of
 two, after multiplying the inequality by two. -/
theorem two_mul_central_le_two_pow {j : ℕ} (hj : 0 < j) :
    2 * Nat.choose (2 * j) j ≤ 2 ^ (2 * j) := by
  have h := Nat.choose_succ_le_two_pow (2 * j - 1) j
  have he : 2 * j - 1 + 1 = 2 * j := by omega
  rw [he] at h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hp : 2 * 2 ^ (2 * (q + 1) - 1) = 2 ^ (2 * (q + 1)) := by
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega,
      show 2 * (q + 1) = (2 * q + 1) + 1 by omega, pow_succ]
    ring
  rw [← hp]
  exact Nat.mul_le_mul_left 2 h

/-- The balanced diagonal sum has an explicit comparison against the even
binomial sum, including the exceptional zero index. -/
theorem two_mul_core_le_even_add_one (m : ℕ) :
    2 * (∑ j ∈ Finset.range (m + 1),
      Nat.choose (2 * m) (2 * j) * Nat.choose (2 * j) j) ≤
      (∑ j ∈ Finset.range (m + 1),
        Nat.choose (2 * m) (2 * j) * 2 ^ (2 * j)) + 1 := by
  let F : ℕ → ℕ := fun j => Nat.choose (2 * m) (2 * j) * Nat.choose (2 * j) j
  let G : ℕ → ℕ := fun j => Nat.choose (2 * m) (2 * j) * 2 ^ (2 * j)
  change 2 * (∑ j ∈ Finset.range (m + 1), F j) ≤
    (∑ j ∈ Finset.range (m + 1), G j) + 1
  rw [Finset.mul_sum]
  calc
    (∑ j ∈ Finset.range (m + 1), 2 * F j) ≤
        ∑ j ∈ Finset.range (m + 1), (G j + if j = 0 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h0 : j = 0
      · subst j
        simp [F, G]
      · have hpos : 0 < j := Nat.pos_of_ne_zero h0
        have hc := Nat.mul_le_mul_left (Nat.choose (2 * m) (2 * j))
          (two_mul_central_le_two_pow hpos)
        dsimp [F, G]
        simp only [h0, if_false, add_zero]
        nlinarith [hc]
    _ = (∑ j ∈ Finset.range (m + 1), G j) + 1 := by
      rw [Finset.sum_add_distrib]
      simp

/-- Scale-explicit bound for the full balanced diagonal sum. -/
theorem four_mul_core_le (m : ℕ) :
    4 * (∑ j ∈ Finset.range (m + 1),
      Nat.choose (2 * m) (2 * j) * Nat.choose (2 * j) j) ≤
      3 ^ (2 * m) + 3 := by
  have h := two_mul_core_le_even_add_one m
  have he := two_mul_even_choose_binomial m
  nlinarith

/-- Comparison of consecutive central binomial coefficients. -/
theorem centralBinom_succ_le_four_mul (m : ℕ) :
    Nat.choose (2 * (m + 1)) (m + 1) ≤ 4 * Nat.choose (2 * m) m := by
  have h := Nat.succ_mul_centralBinom_succ m
  change (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
    2 * (2 * m + 1) * Nat.choose (2 * m) m at h
  nlinarith [Nat.zero_le m, Nat.zero_le (Nat.choose (2 * m) m)]

/-- Sharp outer central estimate used at transverse size at least four. -/
theorem two_mul_choose_add_two_le_two_pow (k : ℕ) :
    2 * Nat.choose (2 * (k + 2)) (k + 2) + 2 ≤ 2 ^ (2 * (k + 2)) := by
  induction k with
  | zero => norm_num [Nat.choose]
  | succ k ih =>
      have hc := centralBinom_succ_le_four_mul (k + 2)
      have hc' : Nat.choose (2 * (k + 2) + 2) (k + 1 + 2) ≤
          4 * Nat.choose (2 * (k + 2)) (k + 2) := by
        simpa only [show 2 * (k + 2 + 1) = 2 * (k + 2) + 2 by omega,
          show k + 2 + 1 = k + 1 + 2 by omega] using hc
      have he : 2 * (k + 1 + 2) = 2 * (k + 2) + 2 := by omega
      rw [he, pow_add]
      norm_num
      nlinarith [ih, hc']

/-- Middle coefficient of the closed marked trace at every positive even size. -/
theorem coeff_trace_even (m : ℕ) :
    (Matrix.trace (widthTwoTransfer ^ (2 * m))).coeff (2 * m) =
      2 * (Nat.choose (2 * m) m : ℤ) +
        2 * ∑ j ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * j) : ℤ) * Nat.choose (2 * j) j := by
  rw [widthTwoTransfer_trace_pow, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_ofNat_mul, coeff_D_pow_two_mul, coeff_D_add_X_pow, coeff_D_sub_X_pow,
    if_pos (show m ≤ 2 * m by omega)]
  ring

/-- Exact balanced cardinality on the actual `2 × (2*(k+1))` torus. -/
theorem card_balanced_even (k : ℕ) :
    Fintype.card (RectBalancedEnvironment 2 (2 * (k + 1))) =
      2 * Nat.choose (2 * (k + 1)) (k + 1) +
        2 * ∑ j ∈ Finset.range (k + 2),
          Nat.choose (2 * (k + 1)) (2 * j) * Nat.choose (2 * j) j := by
  have h := coeff_chargePartition (2 * k + 1)
  have ht := coeff_trace_even (k + 1)
  simp only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h ht
  rw [chargePartition_eq_trace] at h
  simp only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
  rw [ht] at h
  exact_mod_cast h.symm

/-- Evaluation at one counts the complete actual width-two ice carrier. -/
theorem eval_one_chargePartition (l : ℕ) :
    (chargePartition l).eval 1 = (Fintype.card (RectIceEnvironment 2 (l + 1)) : ℤ) := by
  rw [Fintype.card_congr (rectIceEnvironmentArrowEquiv 1 l)]
  unfold chargePartition
  rw [Polynomial.eval_finsetSum]
  simp

/-- Exact total cardinality on every actual `2 × (l+1)` torus. -/
theorem card_all_widthTwo (l : ℕ) :
    Fintype.card (RectIceEnvironment 2 (l + 1)) =
      2 * 2 ^ (l + 1) + 3 ^ (l + 1) + 1 := by
  have h := eval_one_chargePartition l
  rw [chargePartition_eq_trace, widthTwoTransfer_trace_pow] at h
  norm_num [D] at h
  exact_mod_cast h.symm

/-- At every even transverse length at least four, the balanced sector has at
most half the mass of the complete actual width-two ice carrier. -/
theorem two_mul_balanced_le_total (k : ℕ) :
    2 * Fintype.card (RectBalancedEnvironment 2 (2 * (k + 2))) ≤
      Fintype.card (RectIceEnvironment 2 (2 * (k + 2))) := by
  have hb := card_balanced_even (k + 1)
  have ht := card_all_widthTwo (2 * k + 3)
  simp only [show 2 * k + 3 + 1 = 2 * (k + 2) by omega] at ht
  have hc := two_mul_choose_add_two_le_two_pow k
  have hs := four_mul_core_le (k + 2)
  rw [hb, ht]
  nlinarith

/-- Uniform larger-transverse probability obstruction for every even size at
least four.  This applies only at horizontal width two and makes no assertion
about a square or an arbitrary two-sided rectangle limit. -/
theorem rectBalancedProbability_le_half (k : ℕ) :
    rectBalancedProbability 2 (2 * (k + 2)) ≤ 1 / 2 := by
  rw [rectBalancedProbability_eq_card]
  have hposNat : 0 < Fintype.card (RectIceEnvironment 2 (2 * (k + 2))) :=
    Fintype.card_pos
  have hpos : (0 : ℝ) < Fintype.card (RectIceEnvironment 2 (2 * (k + 2))) := by
    exact_mod_cast hposNat
  apply (div_le_iff₀ hpos).2
  have h := two_mul_balanced_le_total k
  have hreal : (2 * Fintype.card (RectBalancedEnvironment 2 (2 * (k + 2))) : ℝ) ≤
      Fintype.card (RectIceEnvironment 2 (2 * (k + 2))) := by
    exact_mod_cast h
  norm_num at hreal ⊢
  linarith

end

end SquareIce.TorusLimit.NativeBalancedWidthTwoObstruction
