import SquareIce.Analysis.AlternatingComparison

/-! The discrete scale choices in the alternating comparison. -/

namespace SquareIce.Analysis.CutoffComparison

/-- Exact rounding to an integer power, including at the endpoint x = 1. -/
theorem exists_power_rounding {b x : ℝ} (hb : 2 ≤ b) (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ b ^ n ∧ b ^ n < b * x := by
  classical
  have hb0 : 0 ≤ b := by linarith
  have hgrow (n : ℕ) : (n : ℝ) + 1 ≤ b ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih hb0
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [mul_nonneg (show 0 ≤ b - 2 by linarith) hn]
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have h : ∃ n : ℕ, x ≤ b ^ n := ⟨n, by linarith [hgrow n]⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero =>
    simp only [pow_zero]
    nlinarith [mul_nonneg (show 0 ≤ b - 2 by linarith) (show 0 ≤ x - 1 by linarith)]
  | succ k =>
    have hk : k < Nat.find h := by omega
    have hlt : b ^ k < x := lt_of_not_ge (Nat.find_min h hk)
    rw [pow_succ]
    simpa only [mul_comm x b] using mul_lt_mul_of_pos_right hlt (show 0 < b by linarith)

/-- The triadic cell side and the dyadic cutoff can be chosen together,
with the rounding losses kept explicitly. -/
theorem exists_triadic_dyadic_rounding {r L : ℝ} (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∃ k j : ℕ, r ≤ (3 : ℝ) ^ k ∧ (3 : ℝ) ^ k < 3 * r ∧
      L * (3 : ℝ) ^ k ≤ (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j < 2 * (L * (3 : ℝ) ^ k) := by
  obtain ⟨k, hk, hk'⟩ := exists_power_rounding (b := (3 : ℝ)) (by norm_num) hr
  have h : 1 ≤ L * (3 : ℝ) ^ k := by
    calc
      1 ≤ L := hL
      _ = L * 1 := by ring
      _ ≤ L * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left (hr.trans hk) (by linarith)
  obtain ⟨j, hj, hj'⟩ := exists_power_rounding (b := (2 : ℝ)) (by norm_num) h
  exact ⟨k, j, hk, hk', hj, hj'⟩

end SquareIce.Analysis.CutoffComparison
