import Mathlib

/-!
# Finite Shannon entropy

We work with real probability masses on finite types. The bounds for
deterministic maps and jointly injective restrictions apply to finite torus
laws and to restrictions of proper colourings.
-/

open scoped BigOperators

namespace SquareIce.TorusLimit.FiniteShannon

open Finset

noncomputable section

variable {α β γ : Type*}

/-- Shannon entropy, with natural logarithms, of masses on a finite set. -/
def entropyOn (s : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ s, Real.negMulLog (p a)

/-- Shannon entropy of a probability distribution on a finite type. -/
def entropy [Fintype α] (p : α → ℝ) : ℝ :=
  entropyOn univ p

/-- The probability mass of the image under a function of finite types. -/
def marginal [Fintype α] [DecidableEq β] (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ univ.filter (fun a => f a = b), p a

theorem continuous_entropy [Fintype α] : Continuous (entropy : (α → ℝ) → ℝ) := by
  unfold entropy entropyOn
  exact continuous_finsetSum _ (fun a _ => Real.continuous_negMulLog.comp (continuous_apply a))

theorem entropyOn_le_log_card {s : Finset α} {p : α → ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1) :
    entropyOn s p ≤ Real.log (s.card : ℝ) := by
  have hs : s.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hsum
  let n : ℝ := s.card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hweights : ∑ _a ∈ s, n⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := s) (w := fun _ => n⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hn.le) hweights (fun a ha => hp a ha)
  simp only [smul_eq_mul, ← mul_sum, hsum, mul_one] at hj
  have hlog : n * Real.negMulLog n⁻¹ = Real.log n := by
    rw [Real.negMulLog, Real.log_inv]
    field_simp
  calc
    entropyOn s p = n * (n⁻¹ * entropyOn s p) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    _ ≤ n * Real.negMulLog n⁻¹ := mul_le_mul_of_nonneg_left hj hn.le
    _ = Real.log (s.card : ℝ) := hlog

theorem entropy_uniform [Fintype α] [Nonempty α] :
    entropy (fun _ : α => (Fintype.card α : ℝ)⁻¹) = Real.log (Fintype.card α : ℝ) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp only [entropy, entropyOn, sum_const, card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp

theorem marginal_nonneg [Fintype α] [DecidableEq β] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (f : α → β) (b : β) :
    0 ≤ marginal p f b :=
  sum_nonneg (fun a _ => hp a)

theorem sum_marginal [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) : ∑ b, marginal p f b = ∑ a, p a := by
  unfold marginal
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) p

theorem le_marginal [Fintype α] [DecidableEq β] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (f : α → β) (a : α) :
    p a ≤ marginal p f (f a) :=
  single_le_sum (f := p) (fun b _ => hp b) (by simp)

private theorem entropyOn_eq_sum_normalized {s : Finset α} {p : α → ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) :
    entropyOn s p =
      Real.negMulLog (∑ a ∈ s, p a) +
        (∑ a ∈ s, p a) * entropyOn s (fun a => p a / ∑ b ∈ s, p b) := by
  let mass := ∑ a ∈ s, p a
  change entropyOn s p = Real.negMulLog mass + mass * entropyOn s (fun a => p a / mass)
  by_cases hmass : mass = 0
  · have hzero := (sum_eq_zero_iff_of_nonneg hp).mp hmass
    simp only [entropyOn, hmass, Real.negMulLog_zero, zero_mul, add_zero]
    exact sum_eq_zero (fun a ha => by rw [hzero a ha, Real.negMulLog_zero])
  · have hterm (a : α) :
        Real.negMulLog (p a) =
          (p a / mass) * Real.negMulLog mass + mass * Real.negMulLog (p a / mass) := by
      rw [← Real.negMulLog_mul, mul_comm mass (p a / mass), div_mul_cancel₀ _ hmass]
    have hsum : ∑ a ∈ s, p a / mass = 1 := by
      rw [← sum_div]
      exact div_self hmass
    simp only [entropyOn, hterm, sum_add_distrib, ← sum_mul, ← mul_sum, hsum, one_mul]

/-- Observing an image loses at most the logarithm of the largest fibre size. -/
theorem entropy_le_entropy_marginal_add_log [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (f : α → β) {M : ℕ}
    (hf : ∀ b, (univ.filter (fun a => f a = b)).card ≤ M) :
    entropy p ≤ entropy (marginal p f) + Real.log (M : ℝ) := by
  have hlocal (b : β) :
      entropyOn (univ.filter (fun a => f a = b)) p ≤
        Real.negMulLog (marginal p f b) + marginal p f b * Real.log (M : ℝ) := by
    let s := univ.filter (fun a => f a = b)
    let mass := marginal p f b
    have hmass : 0 ≤ mass := marginal_nonneg hp f b
    change entropyOn s p ≤ Real.negMulLog mass + mass * Real.log (M : ℝ)
    rw [entropyOn_eq_sum_normalized (fun a _ => hp a)]
    change Real.negMulLog mass + mass * entropyOn s (fun a => p a / mass) ≤ _
    by_cases h : mass = 0
    · simp [h]
    have hs : s.Nonempty := by
      by_contra hn
      exact h (by simp [mass, marginal, ← show s = univ.filter (fun a => f a = b) from rfl,
        not_nonempty_iff_eq_empty.mp hn])
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hmass) _
    refine (entropyOn_le_log_card (fun a _ => div_nonneg (hp a) hmass) ?_).trans
      (Real.log_le_log hcard (by exact_mod_cast hf b))
    rw [← sum_div]
    exact div_self h
  calc
    entropy p = ∑ b, entropyOn (univ.filter (fun a => f a = b)) p := by
      unfold entropy entropyOn
      exact (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ ≤ ∑ b, (Real.negMulLog (marginal p f b) + marginal p f b * Real.log (M : ℝ)) :=
      sum_le_sum (fun b _ => hlocal b)
    _ = entropy (marginal p f) + Real.log (M : ℝ) := by
      rw [sum_add_distrib, ← sum_mul, sum_marginal, hsum, one_mul]
      rfl

private theorem entropyOn_marginal_le [Fintype α] [DecidableEq β]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) (b : β) :
    Real.negMulLog (marginal p f b) ≤ entropyOn (univ.filter (fun a => f a = b)) p := by
  let s := univ.filter (fun a => f a = b)
  let mass := marginal p f b
  have hmass : 0 ≤ mass := marginal_nonneg hp f b
  change Real.negMulLog mass ≤ entropyOn s p
  rw [entropyOn_eq_sum_normalized (fun a _ => hp a)]
  change Real.negMulLog mass ≤ Real.negMulLog mass + mass * entropyOn s (fun a => p a / mass)
  by_cases h : mass = 0
  · simp [h]
  have hpos : 0 < mass := lt_of_le_of_ne hmass (Ne.symm h)
  apply le_add_of_nonneg_right
  refine mul_nonneg hmass (sum_nonneg fun a ha => Real.negMulLog_nonneg
    (div_nonneg (hp a) hmass) ((div_le_iff₀ hpos).2 ?_))
  rw [one_mul]
  change p a ≤ ∑ c ∈ s, p c
  exact single_le_sum (f := p) (fun c _ => hp c) ha

/-- Taking a deterministic image cannot increase finite entropy. -/
theorem entropy_marginal_le [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) :
    entropy (marginal p f) ≤ entropy p := by
  unfold entropy
  calc
    entropyOn univ (marginal p f) ≤ ∑ b, entropyOn (univ.filter (fun a => f a = b)) p :=
      sum_le_sum (fun b _ => entropyOn_marginal_le hp f b)
    _ = entropyOn univ p := by
      unfold entropyOn
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private theorem sum_neg_mul_log_marginal [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (f : α → β) :
    ∑ a, -(p a * Real.log (marginal p f (f a))) = entropy (marginal p f) := by
  calc
    _ = ∑ b : β, ∑ a ∈ univ.filter (fun a => f a = b),
          -(p a * Real.log (marginal p f (f a))) :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by
      unfold entropy entropyOn
      apply sum_congr rfl
      intro b _
      rw [Real.negMulLog_eq_neg, sum_neg_distrib]
      congr 1
      unfold marginal
      rw [sum_mul]
      exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])

/-- The entropy is bounded by the sum of entropies of any finite family of
jointly injective restrictions, which may have different finite ranges. -/
theorem entropy_le_sum_of_injective [Fintype α] {ι : Type*} [Fintype ι]
    {δ : ι → Type*} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    (f : α → ∀ i, δ i) (hf : Function.Injective f) :
    entropy p ≤ ∑ i, entropy (marginal p (fun x => f x i)) := by
  classical
  let m (i : ι) := marginal p (fun x => f x i)
  let q (y : ∀ i, δ i) := ∏ i, m i (y i)
  have hm₀ (i : ι) (y : δ i) : 0 ≤ m i y := marginal_nonneg hp _ _
  have hq₀ (y : ∀ i, δ i) : 0 ≤ q y := prod_nonneg (fun i _ => hm₀ i (y i))
  have hqsum : ∑ y, q y = 1 := by
    unfold q
    have hprod := (Finset.prod_univ_sum (fun i => (univ : Finset (δ i))) m).symm
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    exact prod_eq_one (fun i _ => (sum_marginal p (fun x => f x i)).trans hsum)
  have hqle : ∑ x, q (f x) ≤ 1 := by
    rw [← hqsum, ← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => hq₀ y)
  have hpoint (x : α) :
      Real.negMulLog (p x) ≤ (∑ i, -(p x * Real.log (m i (f x i)))) +
        (q (f x) - p x) := by
    by_cases h : p x = 0
    · simpa only [h, Real.negMulLog_zero, zero_mul, neg_zero, sum_const_zero,
        sub_zero, zero_add] using hq₀ (f x)
    have hx : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h)
    have hm (i : ι) : 0 < m i (f x i) := hx.trans_le (le_marginal hp _ x)
    have hq : 0 < q (f x) := prod_pos (fun i _ => hm i)
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hq hx)
    rw [Real.log_div hq.ne' hx.ne'] at hdiv
    have hr : p x * (q (f x) / p x - 1) = q (f x) - p x := by
      rw [mul_sub, mul_one, mul_comm (p x), div_mul_cancel₀ _ hx.ne']
    have hh := mul_le_mul_of_nonneg_left hdiv hx.le
    rw [hr, mul_sub] at hh
    have hlog : Real.log (q (f x)) = ∑ i, Real.log (m i (f x i)) :=
      Real.log_prod (fun i _ => (hm i).ne')
    rw [sum_neg_distrib, ← mul_sum, ← hlog]
    unfold Real.negMulLog
    linarith only [hh]
  calc
    entropy p ≤ ∑ x, ((∑ i, -(p x * Real.log (m i (f x i)))) +
        (q (f x) - p x)) := sum_le_sum (fun x _ => hpoint x)
    _ ≤ ∑ i, entropy (m i) := by
      rw [sum_add_distrib, sum_sub_distrib, hsum, sum_comm]
      simp_rw [show ∀ i, (∑ x, -(p x * Real.log (m i (f x i)))) = entropy (m i)
        from fun i => sum_neg_mul_log_marginal p (fun x => f x i)]
      exact add_le_of_nonpos_right (sub_nonpos.mpr hqle)

end
end SquareIce.TorusLimit.FiniteShannon
