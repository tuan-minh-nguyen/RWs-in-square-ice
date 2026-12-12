import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Radii and decay rate for the upper tail

For Ray–Spinka, Proposition 4.1, (4.1), we increase the radius in
steps of size proportional to the larger of the current radius and
the inner radius $k$. We choose the largest dyadic factor $2^r$ for
which the steps are large enough and their number is at most $n/4$.
-/

namespace SquareIce.RaySpinka.SelectedZero

private theorem radii {k K r : ℕ} (hsize : 1024 * 2 ^ r ≤ max k K) (a : ℕ) :
    ∃ R : ℕ → ℕ, R 0 = K ∧ 2 ^ a * k ≤ R ((a + 1) * (16 * 2 ^ r)) ∧
      ∀ j, ∃ b : ℕ, 100 ≤ b ∧ R (j + 1) ≤ R j + b ∧
        2 * (2 ^ r * (2 * b)) < max k (R j) := by
  let t := 8 * 2 ^ r
  have ht : 0 < t := by unfold t; positivity
  let R : ℕ → ℕ := Nat.rec K (fun _ z => z + max k z / t)
  have hs (j : ℕ) : R (j + 1) = R j + max k (R j) / t := rfl
  have hm : Monotone R := monotone_nat_of_le_succ (fun j => by rw [hs]; exact Nat.le_add_right _ _)
  have hb (j : ℕ) : 100 ≤ max k (R j) / t := by
    have h := hsize.trans (max_le_max le_rfl (show K ≤ R j from hm (Nat.zero_le j)))
    exact (Nat.le_div_iff_mul_le ht).mpr (by unfold t; omega)
  have hsteps (j l : ℕ) : R j + l * (max k (R j) / t) ≤ R (j + l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← add_assoc, ← Nat.add_assoc, hs (j + l)]
      exact Nat.add_le_add ih (Nat.div_le_div_right (max_le_max le_rfl (hm (Nat.le_add_right _ _))))
  have block (j : ℕ) : R j + max k (R j) ≤ R (j + 16 * 2 ^ r) := by
    refine le_trans (Nat.add_le_add_left ?_ _) (hsteps j _)
    let z := max k (R j)
    have hzt : 1 ≤ z / t := le_trans (by decide) (hb j)
    have hrem : z % t < t := Nat.mod_lt z ht
    have hquot : t ≤ t * (z / t) := by simpa using Nat.mul_le_mul_left t hzt
    rw [show 16 * 2 ^ r = 2 * t by unfold t; ring, mul_assoc]
    change z ≤ 2 * (t * (z / t))
    have := Nat.mod_add_div z t
    omega
  refine ⟨R, rfl, ?_, ?_⟩
  · induction a with
    | zero =>
      simpa using (show k ≤ R 0 + max k (R 0) by omega).trans (block 0)
    | succ a ih =>
      rw [Nat.succ_mul (a + 1), pow_succ]
      refine le_trans ?_ (block _)
      rw [mul_right_comm]
      omega
  · intro j
    refine ⟨max k (R j) / t, hb j, (hs j).le, ?_⟩
    have h := Nat.mul_div_le (max k (R j)) t
    have hp : 0 < max k (R j) := by
      have := (Nat.le_div_iff_mul_le ht).mp (hb j)
      omega
    rw [show t = 8 * 2 ^ r from rfl, mul_assoc] at h
    rw [mul_left_comm (2 ^ r) 2]
    unfold t
    omega

/-- The successor of the chosen dyadic factor violates at least one
constraint. Thus its logarithm controls the logarithm in (4.1). -/
private theorem choose_scale {k K N a n : ℕ} (ha : 1 ≤ a) (hk : 200 ≤ k)
    (hN : 11 ≤ N) (hK : 1024 * 2 ^ N ≤ K) (hn : 192 * 2 ^ N * a ≤ n) :
    ∃ r : ℕ, N ≤ r ∧ 192 * 2 ^ r * a ≤ n ∧ 1024 * 2 ^ r ≤ max k K ∧
      Real.log (min ((n : ℝ) / a) (k : ℝ)) ≤ 2 * r := by
  let P := fun r : ℕ => 192 * 2 ^ r * a ≤ n ∧ 1024 * 2 ^ r ≤ max k K
  have hP : P N := ⟨hn, hK.trans (le_max_right _ _)⟩
  have hNK : N ≤ max k K :=
    (Nat.lt_two_pow_self (n := N)).le.trans (by omega)
  let r := Nat.findGreatest P (max k K)
  have hr : P r := Nat.findGreatest_spec hNK hP
  have hNr : N ≤ r := Nat.le_findGreatest hNK hP
  have hrK : r + 1 ≤ max k K :=
    (Nat.lt_two_pow_self (n := r)).trans_le (by have := hr.2; omega)
  have hnext : ¬ P (r + 1) :=
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self r) hrK
  refine ⟨r, hNr, hr.1, hr.2, ?_⟩
  have ha₀ : 0 < (a : ℝ) := by exact_mod_cast ha
  have hn₀ : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) hn)
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hbound : min ((n : ℝ) / a) (k : ℝ) ≤ 2 ^ (r + 11) := by
    rw [show r + 11 = r + 1 + 10 by omega, pow_add, mul_comm]
    rw [show (2 : ℝ) ^ 10 = 1024 by norm_num]
    by_cases h : 192 * 2 ^ (r + 1) * a ≤ n
    · have hlt : max k K < 1024 * 2 ^ (r + 1) := lt_of_not_ge fun hz => hnext ⟨h, hz⟩
      apply le_trans (min_le_right _ _)
      exact_mod_cast (le_max_left k K).trans hlt.le
    · apply le_trans (min_le_left _ _)
      apply (div_le_iff₀ ha₀).mpr
      exact_mod_cast (le_of_not_ge h).trans
        (Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (by decide : 192 ≤ 1024)))
  refine (Real.log_le_log (by positivity) hbound).trans ?_
  rw [Real.log_pow]
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  refine (mul_le_of_le_one_right (by positivity) hlog).trans ?_
  exact_mod_cast (show r + 11 ≤ 2 * r by omega)

private theorem upper_rate {d L : ℝ} {r J K n : ℕ}
    (hd : 0 < d) (hr : 4 * Real.log 3 ≤ d * r) (hcount : 2 * (J + 2 * K + 2) ≤ n)
    (hlog : L ≤ 2 * r) :
    (Real.exp (d * r)) ^ (J + 2 * K) * (3 * Real.exp (-d * r)) ^ (n - 2) ≤
      Real.exp (-(d / 8) * n * L) := by
  have h₃ : 3 * Real.exp (-d * r) = Real.exp (Real.log 3 + -d * r) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [h₃, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hc : 2 * (((J + 2 * K : ℕ) : ℝ) + 2) ≤ n := by exact_mod_cast hcount
  have hn : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ n by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hdr : 0 ≤ d * r := by positivity
  linarith only [hdr, mul_le_mul_of_nonneg_left hc hdr,
    mul_le_mul_of_nonneg_left hr hn,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ d * n by positivity)]

/-- The radii needed in the exploration and the resulting exponential
bound of Ray–Spinka, Proposition 4.1, (4.1). We allow one additional
dyadic scale and reserve two steps for the initial boundary and the
first entrance. -/
theorem upper_exponents_entry {d : ℝ} (hd : 0 < d) :
    ∃ (C c : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 1 ≤ K ∧ ∀ (k a n : ℕ),
      200 ≤ k → 1 ≤ a → C * a ≤ (n : ℝ) →
        ∃ (r J : ℕ) (R : ℕ → ℕ), 2 ≤ n ∧ 1 ≤ r ∧ R 0 = K ∧ 2 ^ (a + 1) * k ≤ R J ∧
          (∀ j, ∃ b : ℕ, 100 ≤ b ∧ R (j + 1) ≤ R j + b ∧
            2 * (2 ^ r * (2 * b)) < max k (R j)) ∧
          (Real.exp (d * r)) ^ (J + 2 * K) * (3 * Real.exp (-d * r)) ^ (n - 2) ≤
            Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 11 (4 * Real.log 3 / d))
  obtain ⟨hn, hx⟩ := max_le_iff.mp hN.le
  have hN' : 11 ≤ N := by exact_mod_cast hn
  let K := 1024 * (2 : ℕ) ^ N
  have hK : 0 < K := by unfold K; positivity
  refine ⟨((16 * K : ℕ) : ℝ), d / 8, K, by positivity, by positivity, hK, ?_⟩
  intro k a n hk ha hl
  have hcnt : 16 * K * a ≤ n := by exact_mod_cast hl
  have hbase : 192 * 2 ^ N * a ≤ n :=
    (Nat.mul_le_mul_right a (show 192 * 2 ^ N ≤ 16 * K by unfold K; omega)).trans hcnt
  obtain ⟨r, hnr, hrn, hrK, hlog⟩ :=
    choose_scale ha hk hN' (show 1024 * 2 ^ N ≤ K from le_rfl) hbase
  obtain ⟨R, h0, ht, hs⟩ := radii hrK (a + 1)
  let J := (a + 2) * (16 * 2 ^ r)
  have hJ : 4 * J ≤ n := by
    refine le_trans ?_ hrn
    calc
      4 * J ≤ 4 * ((3 * a) * (16 * 2 ^ r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 192 * 2 ^ r * a := by ring
  have hKn : 16 * K ≤ n := (Nat.le_mul_of_pos_right _ ha).trans hcnt
  have hrate : 4 * Real.log 3 ≤ d * r := by
    have hn' : (N : ℝ) ≤ r := by exact_mod_cast hnr
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (hx.trans hn')
  exact ⟨r, J, R, by omega, by omega, h0, ht, hs, upper_rate hd hrate (by omega) hlog⟩

end SquareIce.RaySpinka.SelectedZero
