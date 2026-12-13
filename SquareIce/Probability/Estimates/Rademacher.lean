import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Positivity

/-!
# Finite component-sign averages

This file isolates the exact conditional Rademacher calculations used by the
square-ice component decomposition.  Geometry is fixed; a finite family of
independent symmetric signs is the uniform Boolean product space.
-/

open scoped BigOperators Nat
open Finset

namespace SquareIce
namespace ComponentSigns

variable {ι : Type*}

/-- Uniform averaging over a finite product space factorizes coordinatewise
products.  No independence assumption is hidden in this statement: the uniform
Boolean product used below is the independent-sign model. -/
lemma expect_pi_prod [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (f : ∀ i, κ i → ℝ) :
    (𝔼 x : (∀ i, κ i), ∏ i, f i (x i)) = ∏ i, 𝔼 b, f i b := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_div_distrib]
  rw [Fintype.card_pi]
  push_cast
  rfl

/-- The real representative of a Boolean Rademacher sign. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma spin_sq (b : Bool) : spin b ^ 2 = 1 := by
  cases b <;> simp [spin]

@[simp] lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

@[simp] lemma spin_abs (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

lemma spin_pow_eq_ite (b : Bool) (n : ℕ) :
    spin b ^ n = if Even n then 1 else spin b := by
  cases b
  · simpa [spin] using (neg_one_pow_eq_ite (R := ℝ) (n := n))
  · by_cases hn : Even n <;> simp [spin, hn]

@[simp] lemma expect_spin : (𝔼 b : Bool, spin b) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [spin]

@[simp] lemma expect_spin_pow (n : ℕ) :
    (𝔼 b : Bool, spin b ^ n) = if Even n then 1 else 0 := by
  simp_rw [spin_pow_eq_ite]
  by_cases hn : Even n
  · simp only [hn, if_true]
    exact Fintype.expect_const _
  · simp only [hn, if_false]
    exact expect_spin

/-- Exact finite version of the paper's product-sign formula: a monomial has
mean one when every exponent is even and mean zero otherwise. -/
theorem expect_monomial [Fintype ι] [DecidableEq ι] (m : ι → ℕ) :
    (𝔼 ε : ι → Bool, ∏ i, spin (ε i) ^ m i) =
      ∏ i, (if Even (m i) then 1 else 0) := by
  calc
    (𝔼 ε : ι → Bool, ∏ i, spin (ε i) ^ m i) =
        ∏ i, 𝔼 b : Bool, spin b ^ m i :=
      expect_pi_prod (fun i b ↦ spin b ^ m i)
    _ = ∏ i, (if Even (m i) then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact expect_spin_pow (m i)

lemma expect_monomial_eq_zero_of_odd [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (i : ι) (hi : ¬ Even (m i)) :
    (𝔼 ε : ι → Bool, ∏ j, spin (ε j) ^ m j) = 0 := by
  rw [expect_monomial, Finset.prod_eq_zero (Finset.mem_univ i)]
  simp [hi]

lemma expect_monomial_eq_one_of_even [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, Even (m i)) :
    (𝔼 ε : ι → Bool, ∏ i, spin (ε i) ^ m i) = 1 := by
  rw [expect_monomial]
  apply Finset.prod_eq_one
  intro i hi
  simp [hm i]

end ComponentSigns
end SquareIce

namespace SquareIce.ComponentSigns

/-- A finite signed component sum with frozen coefficients. -/
def band (s : Finset ι) (a : ι → ℝ) (ε : ι → Bool) : ℝ :=
  ∑ i ∈ s, a i * spin (ε i)

/-- The coefficient energy appearing in the conditional Khintchine estimate. -/
def energy (s : Finset ι) (a : ι → ℝ) : ℝ := ∑ i ∈ s, (a i) ^ 2

@[simp] lemma energy_nonneg [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    0 ≤ energy s a := by
  classical
  unfold energy
  positivity

 lemma monomial_single [Fintype ι] [DecidableEq ι] (i : ι) (ε : ι → Bool) :
    (∏ k, spin (ε k) ^ (if k = i then 1 else 0)) = spin (ε i) := by
  classical
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

lemma expect_spin_eval [Fintype ι] [DecidableEq ι] (i : ι) :
    (𝔼 ε : ι → Bool, spin (ε i)) = 0 := by
  classical
  let m : ι → ℕ := fun k ↦ if k = i then 1 else 0
  calc
    (𝔼 ε : ι → Bool, spin (ε i)) =
        𝔼 ε : ι → Bool, ∏ k, spin (ε k) ^ m k := by
      apply Finset.expect_congr rfl
      intro ε hε
      exact (monomial_single i ε).symm
    _ = 0 := expect_monomial_eq_zero_of_odd m i (by simp [m])

lemma expect_band_zero [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, band s a ε) = 0 := by
  unfold band
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.mul_expect, expect_spin_eval, mul_zero]

lemma expect_spin_pair [Fintype ι] [DecidableEq ι] (i j : ι) :
    (𝔼 ε : ι → Bool, spin (ε i) * spin (ε j)) = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [spin_mul_self, if_true]
    exact Fintype.expect_const _
  · rw [if_neg hij]
    let m : ι → ℕ := fun k ↦ if k = i then 1 else if k = j then 1 else 0
    have hmon (ε : ι → Bool) :
        (∏ k, spin (ε k) ^ m k) = spin (ε i) * spin (ε j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ spin (ε k) ^ m k)
        (Finset.mem_univ i)]
      simp only [m, if_pos, pow_one]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro k hk hkj
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki, hkj]
      · simp [eq_comm, hij]
    simp_rw [← hmon]
    apply expect_monomial_eq_zero_of_odd m i
    simp [m]

/-- The component signs are orthonormal, so a signed band has exactly its
coefficient energy as second moment. -/
theorem expect_band_sq [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, (band s a ε) ^ 2) = energy s a := by
  classical
  unfold band energy
  simp_rw [pow_two, Finset.sum_mul_sum]
  calc
    (𝔼 ε : ι → Bool, ∑ i ∈ s, ∑ j ∈ s,
        a i * spin (ε i) * (a j * spin (ε j))) =
        ∑ i ∈ s, 𝔼 ε : ι → Bool, ∑ j ∈ s,
          a i * spin (ε i) * (a j * spin (ε j)) :=
      Finset.expect_sum_comm _ _ _
    _ = ∑ i ∈ s, ∑ j ∈ s, a i * a j * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (𝔼 ε : ι → Bool,
            a i * spin (ε i) * (a j * spin (ε j))) =
            a i * a j * (𝔼 ε : ι → Bool, spin (ε i) * spin (ε j)) := by
          calc
            (𝔼 ε : ι → Bool,
                a i * spin (ε i) * (a j * spin (ε j))) =
                𝔼 ε : ι → Bool,
                  a i * a j * (spin (ε i) * spin (ε j)) := by
              apply Finset.expect_congr rfl
              intro ε hε
              ring
            _ = _ := (Finset.mul_expect _ _ _).symm
        _ = a i * a j * (if i = j then 1 else 0) := by rw [expect_spin_pair]
    _ = ∑ i ∈ s, a i * a i := by simp



/-- `(2n-1)!!`, with the standard convention `(-1)!! = 1`. -/
def oddDF (n : ℕ) : ℕ := (2 * n - 1)‼

@[simp] lemma oddDF_zero : oddDF 0 = 1 := rfl

lemma oddDF_pos (n : ℕ) : 0 < oddDF n := Nat.doubleFactorial_pos _

lemma oddDF_one_le (n : ℕ) : 1 ≤ oddDF n := oddDF_pos n

lemma factorial_two_mul_cast (p : ℕ) (hp : 0 < p) :
    (((2 * p)! : ℕ) : ℝ) = 2 ^ p * (p ! : ℝ) * (oddDF p : ℝ) := by
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * p - 1)
  have he : 2 * p - 1 + 1 = 2 * p := by omega
  rw [he, Nat.doubleFactorial_two_mul] at h
  unfold oddDF
  exact_mod_cast h

/-- The exact coefficient identity in the inductive proof of Khintchine's
inequality with Gaussian even-moment constants. -/
theorem choose_two_mul_mul_oddDF (k q : ℕ) :
    (Nat.choose (2 * (k + q)) (2 * k) : ℝ) * (oddDF q : ℝ) * (oddDF k : ℝ) =
      (Nat.choose (k + q) k : ℝ) * (oddDF (k + q) : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp [oddDF]
  by_cases hq : q = 0
  · subst q
    simp [oddDF]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  have hkp : 0 < k + q := by omega
  rw [Nat.cast_choose ℝ (show k ≤ k + q by omega),
    Nat.cast_choose ℝ (show 2 * k ≤ 2 * (k + q) by omega)]
  have hp_sub : k + q - k = q := by omega
  have hsub : 2 * (k + q) - 2 * k = 2 * q := by omega
  rw [hsub, hp_sub]
  rw [factorial_two_mul_cast (k + q) hkp,
    factorial_two_mul_cast k hkpos, factorial_two_mul_cast q hqpos]
  have hkfac : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hqfac : ((q ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hpfac : (((k + q) ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hkodd : (oddDF k : ℝ) ≠ 0 := by
    exact_mod_cast (oddDF_pos k).ne'
  have hqodd : (oddDF q : ℝ) ≠ 0 := by
    exact_mod_cast (oddDF_pos q).ne'
  have hpodd : (oddDF (k + q) : ℝ) ≠ 0 := by
    exact_mod_cast (oddDF_pos (k + q)).ne'
  rw [pow_add]
  field_simp

theorem choose_two_mul_oddDF_le (p k : ℕ) (hk : k ≤ p) :
    (Nat.choose (2 * p) (2 * k) : ℝ) * (oddDF (p - k) : ℝ) ≤
      (Nat.choose p k : ℝ) * (oddDF p : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have hchoose : 0 ≤ (Nat.choose (2 * (k + q)) (2 * k) : ℝ) * (oddDF q : ℝ) := by
    positivity
  calc
    (Nat.choose (2 * (k + q)) (2 * k) : ℝ) * (oddDF q : ℝ) =
        (Nat.choose (2 * (k + q)) (2 * k) : ℝ) * (oddDF q : ℝ) * 1 := by ring
    _ ≤ (Nat.choose (2 * (k + q)) (2 * k) : ℝ) * (oddDF q : ℝ) * (oddDF k : ℝ) := by
      gcongr
      exact_mod_cast oddDF_one_le k
    _ = (Nat.choose (k + q) k : ℝ) * (oddDF (k + q) : ℝ) :=
      choose_two_mul_mul_oddDF k q


lemma sum_range_even_two_mul (f : ℕ → ℝ) (p : ℕ) :
    (∑ r ∈ (Finset.range (2 * p + 1)).filter (fun r ↦ Even r), f r) =
      ∑ k ∈ Finset.range (p + 1), f (2 * k) := by
  classical
  symm
  apply Finset.sum_bij (fun k hk ↦ 2 * k)
  · intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, ⟨k, by omega⟩⟩
    have hk' := Finset.mem_range.mp hk
    omega
  · intro k hk l hl hkl
    omega
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨k, hk⟩ := hr.2
    refine ⟨k, Finset.mem_range.mpr ?_, ?_⟩
    · have hr' := Finset.mem_range.mp hr.1
      omega
    · omega
  · intro k hk
    rfl

/-- Average an even power after adding one fresh symmetric sign. -/
lemma expect_add_spin_pow_two_mul (a y : ℝ) (p : ℕ) :
    (𝔼 b : Bool, (a * spin b + y) ^ (2 * p)) =
      ∑ k ∈ Finset.range (p + 1),
        a ^ (2 * k) * y ^ (2 * p - 2 * k) * (Nat.choose (2 * p) (2 * k) : ℝ) := by
  classical
  simp_rw [add_pow]
  rw [Finset.expect_sum_comm]
  calc
    (∑ r ∈ Finset.range (2 * p + 1),
        𝔼 b : Bool, (a * spin b) ^ r * y ^ (2 * p - r) *
          (Nat.choose (2 * p) r : ℝ)) =
        ∑ r ∈ Finset.range (2 * p + 1),
          if Even r then a ^ r * y ^ (2 * p - r) * (Nat.choose (2 * p) r : ℝ)
          else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      calc
        (𝔼 b : Bool, (a * spin b) ^ r * y ^ (2 * p - r) *
            (Nat.choose (2 * p) r : ℝ)) =
            𝔼 b : Bool, (a ^ r * y ^ (2 * p - r) *
              (Nat.choose (2 * p) r : ℝ)) * spin b ^ r := by
          apply Finset.expect_congr rfl
          intro b hb
          rw [mul_pow]
          ring
        _ = (a ^ r * y ^ (2 * p - r) * (Nat.choose (2 * p) r : ℝ)) *
            (𝔼 b : Bool, spin b ^ r) := (Finset.mul_expect _ _ _).symm
        _ = _ := by
          rw [expect_spin_pow]
          by_cases h : Even r <;> simp [h]
    _ = ∑ r ∈ (Finset.range (2 * p + 1)).filter (fun r ↦ Even r),
          a ^ r * y ^ (2 * p - r) * (Nat.choose (2 * p) r : ℝ) := by
      rw [Finset.sum_filter]
    _ = _ := sum_range_even_two_mul _ p

lemma band_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (b : β → ℝ) (ε : α → Bool) :
    band Finset.univ (b ∘ e) ε =
      band Finset.univ b (Equiv.piCongrLeft (fun _ ↦ Bool) e ε) := by
  classical
  unfold band
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i hi
  simp

lemma energy_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (b : β → ℝ) :
    energy Finset.univ (b ∘ e) = energy Finset.univ b := by
  classical
  unfold energy
  exact Equiv.sum_comp e (fun j ↦ b j ^ 2)

lemma band_option_split {α : Type*} [Fintype α] (a : Option α → ℝ)
    (b : Bool) (ε : α → Bool) :
    band Finset.univ a
        (Equiv.piOptionEquivProd.symm (b, ε) : Option α → Bool) =
      a none * spin b + band Finset.univ (a ∘ some) ε := by
  classical
  simp [band, Fintype.sum_option]

lemma energy_option_split {α : Type*} [Fintype α] (a : Option α → ℝ) :
    energy Finset.univ a = (a none) ^ 2 + energy Finset.univ (a ∘ some) := by
  classical
  simp [energy, Fintype.sum_option]

/-- Khintchine's inequality with the exact Gaussian even-moment constant,
for a finite signed component sum over the whole index type. -/
theorem expect_band_univ_pow_two_mul_le {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (a : α → ℝ) (p : ℕ),
      (𝔼 ε : α → Bool, (band Finset.univ a ε) ^ (2 * p)) ≤
        (oddDF p : ℝ) * (energy Finset.univ a) ^ p := by
  refine Fintype.induction_empty_option
    (P := fun α => ∀ [DecidableEq α] (a : α → ℝ) (p : ℕ),
      (𝔼 ε : α → Bool, (band Finset.univ a ε) ^ (2 * p)) ≤
        (oddDF p : ℝ) * (energy Finset.univ a) ^ p)
    (fun α β hβ e ih ↦ ?_) (by
      intro c a p
      cases p <;> simp [band, energy, oddDF])
    (fun γ hγ ih ↦ ?_) α
  · let := Fintype.ofEquiv _ e.symm
    intro c b p
    let : DecidableEq α := Classical.decEq α
    let E := Equiv.piCongrLeft (fun _ : β ↦ Bool) e
    calc
      (𝔼 η : β → Bool, (band Finset.univ b η) ^ (2 * p)) =
          𝔼 ε : α → Bool, (band Finset.univ (b ∘ e) ε) ^ (2 * p) := by
        symm
        apply Fintype.expect_equiv E
        intro ε
        exact congrArg (· ^ (2 * p)) (band_comp_equiv e b ε)
      _ ≤ (oddDF p : ℝ) * (energy Finset.univ (b ∘ e)) ^ p := ih (b ∘ e) p
      _ = (oddDF p : ℝ) * (energy Finset.univ b) ^ p := by
        rw [energy_comp_equiv e b]
  · intro c a p
    let : DecidableEq γ := Classical.decEq γ
    have hsplit :
        (𝔼 η : Option γ → Bool, (band Finset.univ a η) ^ (2 * p)) =
          𝔼 b : Bool, 𝔼 ε : γ → Bool,
            (a none * spin b + band Finset.univ (a ∘ some) ε) ^ (2 * p) := by
      calc
        (𝔼 η : Option γ → Bool, (band Finset.univ a η) ^ (2 * p)) =
            𝔼 z : Bool × (γ → Bool),
              (band Finset.univ a
                (Equiv.piOptionEquivProd.symm z : Option γ → Bool)) ^ (2 * p) := by
          apply Fintype.expect_equiv Equiv.piOptionEquivProd
          intro η
          simp only [Equiv.symm_apply_apply]
        _ = 𝔼 b : Bool, 𝔼 ε : γ → Bool,
            (a none * spin b + band Finset.univ (a ∘ some) ε) ^ (2 * p) := by
          rw [← Finset.univ_product_univ, Finset.expect_product]
          simp_rw [band_option_split]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (p + 1)) :
        (𝔼 ε : γ → Bool,
          (a none) ^ (2 * k) * (band Finset.univ (a ∘ some) ε) ^ (2 * p - 2 * k) *
            (Nat.choose (2 * p) (2 * k) : ℝ)) ≤
          (oddDF p : ℝ) * ((a none) ^ (2 * k) *
            (energy Finset.univ (a ∘ some)) ^ (p - k) * (Nat.choose p k : ℝ)) := by
      have hkp : k ≤ p := by
        have hk' := Finset.mem_range.mp hk
        omega
      have hpow : 2 * p - 2 * k = 2 * (p - k) := by omega
      rw [hpow]
      calc
        (𝔼 ε : γ → Bool,
          (a none) ^ (2 * k) * (band Finset.univ (a ∘ some) ε) ^ (2 * (p - k)) *
            (Nat.choose (2 * p) (2 * k) : ℝ)) =
            (a none) ^ (2 * k) * (Nat.choose (2 * p) (2 * k) : ℝ) *
              (𝔼 ε : γ → Bool, (band Finset.univ (a ∘ some) ε) ^ (2 * (p - k))) := by
          calc
            (𝔼 ε : γ → Bool,
              (a none) ^ (2 * k) * (band Finset.univ (a ∘ some) ε) ^ (2 * (p - k)) *
                (Nat.choose (2 * p) (2 * k) : ℝ)) =
                𝔼 ε : γ → Bool,
                  ((a none) ^ (2 * k) * (Nat.choose (2 * p) (2 * k) : ℝ)) *
                    (band Finset.univ (a ∘ some) ε) ^ (2 * (p - k)) := by
              apply Finset.expect_congr rfl
              intro ε hε
              ring
            _ = _ := (Finset.mul_expect _ _ _).symm
        _ ≤ (a none) ^ (2 * k) * (Nat.choose (2 * p) (2 * k) : ℝ) *
            ((oddDF (p - k) : ℝ) * (energy Finset.univ (a ∘ some)) ^ (p - k)) := by
          apply mul_le_mul_of_nonneg_left (ih (a ∘ some) (p - k))
          exact mul_nonneg (Even.pow_nonneg ⟨k, by omega⟩ _) (Nat.cast_nonneg _)
        _ = ((Nat.choose (2 * p) (2 * k) : ℝ) * (oddDF (p - k) : ℝ)) *
            ((a none) ^ (2 * k) * (energy Finset.univ (a ∘ some)) ^ (p - k)) := by ring
        _ ≤ ((Nat.choose p k : ℝ) * (oddDF p : ℝ)) *
            ((a none) ^ (2 * k) * (energy Finset.univ (a ∘ some)) ^ (p - k)) := by
          apply mul_le_mul_of_nonneg_right (choose_two_mul_oddDF_le p k hkp)
          exact mul_nonneg (Even.pow_nonneg ⟨k, by omega⟩ _)
            (pow_nonneg (energy_nonneg Finset.univ (a ∘ some)) _)
        _ = (oddDF p : ℝ) * ((a none) ^ (2 * k) *
            (energy Finset.univ (a ∘ some)) ^ (p - k) * (Nat.choose p k : ℝ)) := by ring
    refine hsplit.le.trans ?_
    rw [Finset.expect_comm]
    simp_rw [expect_add_spin_pow_two_mul]
    rw [Finset.expect_sum_comm]
    calc
      (∑ k ∈ Finset.range (p + 1), 𝔼 ε : γ → Bool,
        (a none) ^ (2 * k) * (band Finset.univ (a ∘ some) ε) ^ (2 * p - 2 * k) *
          (Nat.choose (2 * p) (2 * k) : ℝ)) ≤
        ∑ k ∈ Finset.range (p + 1),
          (oddDF p : ℝ) * ((a none) ^ (2 * k) *
            (energy Finset.univ (a ∘ some)) ^ (p - k) * (Nat.choose p k : ℝ)) := by
          exact Finset.sum_le_sum hterm
      _ = (oddDF p : ℝ) * ((a none) ^ 2 + energy Finset.univ (a ∘ some)) ^ p := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← pow_mul]
      _ = (oddDF p : ℝ) * (energy Finset.univ a) ^ p := by
        rw [energy_option_split]

/-- Khintchine's inequality for any finite band; coefficients outside the
band are simply set to zero. -/
theorem expect_band_pow_two_mul_le [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (p : ℕ) :
    (𝔼 ε : ι → Bool, (band s a ε) ^ (2 * p)) ≤
      (oddDF p : ℝ) * (energy s a) ^ p := by
  classical
  let a' : ι → ℝ := fun i ↦ if i ∈ s then a i else 0
  have hb (ε : ι → Bool) : band Finset.univ a' ε = band s a ε := by
    unfold band
    symm
    calc
      (∑ i ∈ s, a i * spin (ε i)) = ∑ i ∈ s, a' i * spin (ε i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [a', hi]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i hi his
        simp [a', his]
  have he : energy Finset.univ a' = energy s a := by
    unfold energy
    symm
    calc
      (∑ i ∈ s, a i ^ 2) = ∑ i ∈ s, a' i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [a', hi]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro i hi his
        simp [a', his]
  calc
    (𝔼 ε : ι → Bool, (band s a ε) ^ (2 * p)) =
        𝔼 ε : ι → Bool, (band Finset.univ a' ε) ^ (2 * p) := by
      apply Finset.expect_congr rfl
      intro ε hε
      rw [hb]
    _ ≤ (oddDF p : ℝ) * (energy Finset.univ a') ^ p :=
      expect_band_univ_pow_two_mul_le a' p
    _ = (oddDF p : ℝ) * (energy s a) ^ p := by rw [he]

/-- Exact product moment of two signed bands: only shared components
survive conditional averaging. -/
theorem expect_band_mul [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (a b : ι → ℝ) :
    (𝔼 ε : ι → Bool, band s a ε * band t b ε) =
      ∑ i ∈ s ∩ t, a i * b i := by
  classical
  unfold band
  simp_rw [Finset.sum_mul_sum]
  calc
    (𝔼 ε : ι → Bool, ∑ i ∈ s, ∑ j ∈ t,
        a i * spin (ε i) * (b j * spin (ε j))) =
        ∑ i ∈ s, 𝔼 ε : ι → Bool, ∑ j ∈ t,
          a i * spin (ε i) * (b j * spin (ε j)) :=
      Finset.expect_sum_comm _ _ _
    _ = ∑ i ∈ s, ∑ j ∈ t, a i * b j * (if i = j then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (𝔼 ε : ι → Bool, a i * spin (ε i) * (b j * spin (ε j))) =
            𝔼 ε : ι → Bool, a i * b j * (spin (ε i) * spin (ε j)) := by
          apply Finset.expect_congr rfl
          intro ε hε
          ring
        _ = a i * b j * (𝔼 ε : ι → Bool, spin (ε i) * spin (ε j)) :=
          (Finset.mul_expect _ _ _).symm
        _ = _ := by rw [expect_spin_pair]
    _ = ∑ i ∈ s, if i ∈ t then a i * b i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hit : i ∈ t <;> simp [hit]
    _ = ∑ i ∈ s ∩ t, a i * b i := Finset.sum_ite_mem s t _

/-- Distinct component signs cancel even when the two bands are not
separately assumed independent in the statement. -/
theorem expect_band_mul_eq_zero [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, ∀ _ : i ∈ t, a i * b i = 0) :
    (𝔼 ε : ι → Bool, band s a ε * band t b ε) = 0 := by
  rw [expect_band_mul]
  apply Finset.sum_eq_zero
  intro i hi
  exact h i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2

theorem expect_disjoint_bands_mul [Fintype ι] [DecidableEq ι]
    (s t : Finset ι) (hst : Disjoint s t) (a b : ι → ℝ) :
    (𝔼 ε : ι → Bool, band s a ε * band t b ε) = 0 := by
  apply expect_band_mul_eq_zero
  intro i his hit
  exact (Finset.disjoint_left.mp hst his hit).elim

/-- A band viewed on its own sign coordinates. -/
def subBand (s : Finset ι) (a : ι → ℝ) (ε : s → Bool) : ℝ :=
  ∑ i : s, a i * spin (ε i)

/-- The Boolean sign space splits into the coordinates in `s` and those
outside `s`. -/
def splitSigns [DecidableEq ι] (s : Finset ι) :
    ((s → Bool) × ({x // x ∉ s} → Bool)) ≃ (ι → Bool) :=
  (Equiv.sumPiEquivProdPi (fun _ : (s ⊕ {x // x ∉ s}) ↦ Bool)).symm.trans
    (Equiv.piCongrLeft (fun _ ↦ Bool) (Equiv.sumCompl (fun x ↦ x ∈ s)))

lemma splitSigns_apply_mem [DecidableEq ι] (s : Finset ι)
    (u : s → Bool) (v : {x // x ∉ s} → Bool) (i : ι) (hi : i ∈ s) :
    splitSigns s (u, v) i = u ⟨i, hi⟩ := by
  let j : s := ⟨i, hi⟩
  change (Equiv.piCongrLeft (fun _ ↦ Bool) (Equiv.sumCompl (fun x ↦ x ∈ s))
    ((Equiv.sumPiEquivProdPi (fun _ : (s ⊕ {x // x ∉ s}) ↦ Bool)).symm
      (u, v))) i = u j
  rw [← show (Equiv.sumCompl (fun x ↦ x ∈ s)) (Sum.inl j) = i from rfl]
  exact Equiv.piCongrLeft_sumInl _ _ _ _ j

lemma splitSigns_apply_notMem [DecidableEq ι] (s : Finset ι)
    (u : s → Bool) (v : {x // x ∉ s} → Bool) (i : ι) (hi : i ∉ s) :
    splitSigns s (u, v) i = v ⟨i, hi⟩ := by
  let j : {x // x ∉ s} := ⟨i, hi⟩
  change (Equiv.piCongrLeft (fun _ ↦ Bool) (Equiv.sumCompl (fun x ↦ x ∈ s))
    ((Equiv.sumPiEquivProdPi (fun _ : (s ⊕ {x // x ∉ s}) ↦ Bool)).symm
      (u, v))) i = v j
  rw [← show (Equiv.sumCompl (fun x ↦ x ∈ s)) (Sum.inr j) = i from rfl]
  exact Equiv.piCongrLeft_sumInr _ _ _ _ j

lemma band_eq_subBand [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (ε : ι → Bool) :
    band s a ε = subBand s a (fun i ↦ ε i) := by
  classical
  unfold band subBand
  exact (Finset.sum_coe_sort s (fun i ↦ a i * spin (ε i))).symm

lemma band_split_left [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (u : s → Bool) (v : {x // x ∉ s} → Bool) :
    band s a (splitSigns s (u, v)) = subBand s a u := by
  rw [band_eq_subBand]
  unfold subBand
  apply Finset.sum_congr rfl
  intro i hi
  change a (i : ι) * spin (splitSigns s (u, v) (i : ι)) = a (i : ι) * spin (u i)
  rw [splitSigns_apply_mem s u v i i.property]

lemma band_split_right [Fintype ι] [DecidableEq ι] {s t : Finset ι}
    (hst : Disjoint s t) (b : ι → ℝ)
    (u : s → Bool) (v : {x // x ∉ s} → Bool) :
    band t b (splitSigns s (u, v)) =
      subBand t b (fun j ↦ v ⟨j, by
        intro hjs
        exact Finset.disjoint_left.mp hst hjs j.property⟩) := by
  rw [band_eq_subBand]
  unfold subBand
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : (j : ι) ∉ s := by
    intro h
    exact Finset.disjoint_left.mp hst h j.property
  change b (j : ι) * spin (splitSigns s (u, v) (j : ι)) =
    b (j : ι) * spin (v ⟨j, hjs⟩)
  rw [splitSigns_apply_notMem s u v j hjs]

/-- Disjoint finite signed bands are independent in the strongest finite
observable sense: expectations of all products factor, not just second
moments. -/
theorem expect_disjoint_band_observable_mul [Fintype ι] [DecidableEq ι]
    {s t : Finset ι} (hst : Disjoint s t) (a b : ι → ℝ) (F G : ℝ → ℝ) :
    (𝔼 ε : ι → Bool, F (band s a ε) * G (band t b ε)) =
      (𝔼 ε : ι → Bool, F (band s a ε)) *
        (𝔼 ε : ι → Bool, G (band t b ε)) := by
  classical
  let GF : ({x // x ∉ s} → Bool) → ℝ := fun v ↦
    G (subBand t b (fun j ↦ v ⟨j, by
      intro h
      exact Finset.disjoint_left.mp hst h j.property⟩))
  have hPoint (u : s → Bool) (v : {x // x ∉ s} → Bool) :
      F (subBand s a u) * GF v =
        F (band s a (splitSigns s (u, v))) * G (band t b (splitSigns s (u, v))) := by
    rw [band_split_left, band_split_right hst]
  have hLeft :
      (𝔼 ε : ι → Bool, F (band s a ε)) = 𝔼 u : s → Bool, F (subBand s a u) := by
    calc
      (𝔼 ε : ι → Bool, F (band s a ε)) =
          𝔼 z : (s → Bool) × ({x // x ∉ s} → Bool),
            F (band s a (splitSigns s z)) := by
        symm
        apply Fintype.expect_equiv (splitSigns s)
        intro z
        rfl
      _ = 𝔼 u : s → Bool, 𝔼 v : {x // x ∉ s} → Bool,
            F (band s a (splitSigns s (u, v))) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
      _ = 𝔼 u : s → Bool, 𝔼 v : {x // x ∉ s} → Bool, F (subBand s a u) := by
        simp_rw [band_split_left]
      _ = 𝔼 u : s → Bool, F (subBand s a u) := by
        apply Finset.expect_congr rfl
        intro u hu
        exact Fintype.expect_const _
  have hRight :
      (𝔼 ε : ι → Bool, G (band t b ε)) = 𝔼 v : {x // x ∉ s} → Bool, GF v := by
    calc
      (𝔼 ε : ι → Bool, G (band t b ε)) =
          𝔼 z : (s → Bool) × ({x // x ∉ s} → Bool),
            G (band t b (splitSigns s z)) := by
        symm
        apply Fintype.expect_equiv (splitSigns s)
        intro z
        rfl
      _ = 𝔼 u : s → Bool, 𝔼 v : {x // x ∉ s} → Bool,
            G (band t b (splitSigns s (u, v))) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
      _ = 𝔼 v : {x // x ∉ s} → Bool, 𝔼 u : s → Bool,
            G (band t b (splitSigns s (u, v))) := Finset.expect_comm _ _ _
      _ = 𝔼 v : {x // x ∉ s} → Bool, 𝔼 u : s → Bool, GF v := by
        apply Finset.expect_congr rfl
        intro v hv
        apply Finset.expect_congr rfl
        intro u hu
        dsimp [GF]
        rw [band_split_right hst]
      _ = 𝔼 v : {x // x ∉ s} → Bool, GF v := by
        apply Finset.expect_congr rfl
        intro v hv
        exact Fintype.expect_const _
  rw [hLeft, hRight]
  calc
    (𝔼 ε : ι → Bool, F (band s a ε) * G (band t b ε)) =
        𝔼 z : (s → Bool) × ({x // x ∉ s} → Bool),
          F (band s a (splitSigns s z)) * G (band t b (splitSigns s z)) := by
      symm
      apply Fintype.expect_equiv (splitSigns s)
      intro z
      rfl
    _ = 𝔼 u : s → Bool, 𝔼 v : {x // x ∉ s} → Bool,
          F (subBand s a u) * GF v := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro u hu
      apply Finset.expect_congr rfl
      intro v hv
      exact (hPoint u v).symm
    _ = (𝔼 u : s → Bool, F (subBand s a u)) *
        (𝔼 v : {x // x ∉ s} → Bool, GF v) := (Fintype.expect_mul_expect _ _).symm

/-- Finite-component form of the sign-moment formula used after the
augmented conditioning in the paper. -/
theorem expect_finset_monomial [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (m : ι → ℕ) :
    (𝔼 ε : ι → Bool, ∏ i ∈ s, spin (ε i) ^ m i) =
      if ∀ i ∈ s, Even (m i) then 1 else 0 := by
  classical
  let m' : ι → ℕ := fun i ↦ if i ∈ s then m i else 0
  have hm (ε : ι → Bool) :
      (∏ i, spin (ε i) ^ m' i) = ∏ i ∈ s, spin (ε i) ^ m i := by
    symm
    calc
      (∏ i ∈ s, spin (ε i) ^ m i) = ∏ i ∈ s, spin (ε i) ^ m' i := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [m', hi]
      _ = _ := by
        apply Finset.prod_subset (Finset.subset_univ s)
        intro i hi his
        simp [m', his]
  calc
    (𝔼 ε : ι → Bool, ∏ i ∈ s, spin (ε i) ^ m i) =
        𝔼 ε : ι → Bool, ∏ i, spin (ε i) ^ m' i := by
      apply Finset.expect_congr rfl
      intro ε hε
      exact (hm ε).symm
    _ = ∏ i, (if Even (m' i) then 1 else 0) := expect_monomial m'
    _ = if ∀ i ∈ s, Even (m i) then 1 else 0 := by
      by_cases h : ∀ i ∈ s, Even (m i)
      · rw [if_pos h]
        apply Finset.prod_eq_one
        intro i hi
        by_cases his : i ∈ s <;> simp [m', his, h i]
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hi, hodd⟩ := h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [m', hi, hodd]

/-- Retaining disjoint component bands adds their signed fields. -/
lemma band_union [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    (a : ι → ℝ) (ε : ι → Bool) :
    band (s ∪ t) a ε = band s a ε + band t a ε := by
  exact Finset.sum_union hst

/-- Subtracting a smaller component cutoff leaves exactly the complementary
band, as in `h_{≤L} - h_{≤R} = ψ_{R,L}`. -/
lemma band_sdiff [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (a : ι → ℝ) (ε : ι → Bool) :
    band t a ε - band s a ε = band (t \ s) a ε := by
  have h := Finset.sum_sdiff (f := fun i ↦ a i * spin (ε i)) hst
  change band (t \ s) a ε + band s a ε = band t a ε at h
  change band t a ε - band s a ε = band (t \ s) a ε
  linarith

/-- If only one component can contribute on a local edge, a radius mask
simply switches that component's signed increment on or off. -/
lemma band_eq_ite_of_unique [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ι) (hc : ∀ i ∈ s, i ≠ c → a i = 0) (ε : ι → Bool) :
    band s a ε = if c ∈ s then a c * spin (ε c) else 0 := by
  classical
  by_cases hcs : c ∈ s
  · rw [if_pos hcs]
    unfold band
    apply Finset.sum_eq_single_of_mem c hcs
    intro i hi hic
    simp [hc i hi hic]
  · rw [if_neg hcs]
    unfold band
    apply Finset.sum_eq_zero
    intro i hi
    have hic : i ≠ c := by
      intro h
      subst i
      exact hcs hi
    simp [hc i hi hic]

lemma band_eq_masked_gradient [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ι) (hc : ∀ i ∈ s, i ≠ c → a i = 0) (g : ℝ) (ε : ι → Bool)
    (hg : g = a c * spin (ε c)) :
    band s a ε = if c ∈ s then g else 0 := by
  rw [band_eq_ite_of_unique s a c hc ε]
  by_cases hcs : c ∈ s <;> simp [hcs, hg]

lemma abs_band_le_one_of_masked_gradient [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (c : ι)
    (hc : ∀ i ∈ s, i ≠ c → a i = 0) (g : ℝ) (ε : ι → Bool)
    (hg : g = a c * spin (ε c)) (hg1 : |g| ≤ 1) :
    |band s a ε| ≤ 1 := by
  rw [band_eq_masked_gradient s a c hc g ε hg]
  by_cases hcs : c ∈ s <;> simp [hcs, hg1]

end SquareIce.ComponentSigns
