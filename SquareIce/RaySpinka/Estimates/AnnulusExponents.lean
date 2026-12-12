import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Constants in the dyadic annulus estimate

In Step 3 of the proof of Ray–Spinka, Proposition 4.1, we take the
number $m(i)$ of steps proportional to $i$, with a constant offset.
We choose a common rate for decay in the width $u$ and in the excess
of $i$ over half that width.
-/

namespace SquareIce.RaySpinka.SelectedZero

/-- We absorb the factor $B$ per step by choosing a sufficiently small
slope for $m$. We then decrease the decay rate to cover both terms. -/
theorem annulus_exponents {C c B d : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hd : 0 < d) :
    ∃ (m : ℕ → ℕ) (A e : ℝ), 1 ≤ A ∧ 0 < e ∧ ∀ (u i w : ℕ),
      4 ≤ u → u / 2 ≤ i → i ≤ 2 * w →
      C * 2 ≤ (m i : ℝ) ∧ 4 ≤ m i ∧
      B ^ (m i + (⌊e * (u : ℝ)⌋₊ + 1)) * Real.exp (-d * w) +
        Real.exp (-c * m i * Real.log 2) ≤
        A * Real.exp (-e * u) * Real.exp (-e * ((i - u / 2 : ℕ) : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (C * 2) 4)
  obtain ⟨hC, h₄⟩ := max_le_iff.mp hN.le
  have hn : 4 ≤ N := by exact_mod_cast h₄
  have hlog := Real.log_nonneg hB
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := d / (8 * (Real.log B + 1))
  have ha : 0 < a := by unfold a; positivity
  have heq : a * (8 * (Real.log B + 1)) = d := div_mul_cancel₀ _ (by positivity)
  let e := min a (c * Real.log 2 * a / 4)
  have he : 0 < e := by unfold e; positivity
  let m := fun i : ℕ => N + ⌊a * (i : ℝ)⌋₊
  let L := ((N : ℝ) + 1) * Real.log B
  refine ⟨m, Real.exp L + 1, e, le_add_of_nonneg_left (Real.exp_pos _).le, he, ?_⟩
  intro u i w hu hi hw
  have hNm : N ≤ m i := Nat.le_add_right _ _
  refine ⟨hC.trans (by exact_mod_cast hNm), hn.trans hNm, ?_⟩
  have hupper : (m i : ℝ) ≤ N + a * i := by
    unfold m
    rw [Nat.cast_add]
    exact add_le_add le_rfl (Nat.floor_le (by positivity))
  have hlower : a * i ≤ (m i : ℝ) := by
    unfold m
    rw [Nat.cast_add]
    linarith only [h₄, Nat.lt_floor_add_one (a * i)]
  let j := i - u / 2
  have hu' : (u : ℝ) ≤ 3 * i := by exact_mod_cast (show u ≤ 3 * i by omega)
  have hj : (j : ℝ) ≤ i := by exact_mod_cast (Nat.sub_le i (u / 2))
  have hw' : (i : ℝ) ≤ 2 * w := by exact_mod_cast hw
  have heu : e * u ≤ 3 * (a * i) := by
    linarith only [mul_le_mul (min_le_left a (c * Real.log 2 * a / 4)) hu'
      (Nat.cast_nonneg u) ha.le]
  have hej : e * j ≤ a * i :=
    mul_le_mul (min_le_left _ _) hj (Nat.cast_nonneg _) ha.le
  have hpow (n : ℕ) : B ^ n = Real.exp (n * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hB] : 0 < B)]
  rw [add_mul, one_mul, add_mul]
  apply add_le_add
  · rw [hpow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have hm := (Nat.floor_le (show 0 ≤ e * u by positivity)).trans heu
    have hsum : (m i : ℝ) + (⌊e * (u : ℝ)⌋₊ + 1 : ℝ) ≤ N + 1 + 4 * (a * i) := by
      linarith only [hupper, hm]
    change _ ≤ L + -e * u + -e * j
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hsum hlog, heu, hej,
      mul_le_mul_of_nonneg_left hw' hd.le, congrArg (fun z => z * (i : ℝ)) heq]
  · rw [← Real.exp_add, Real.exp_le_exp]
    have hrate : 4 * e ≤ c * Real.log 2 * a := by
      linarith only [show e ≤ c * Real.log 2 * a / 4 from min_le_right _ _]
    have hij : (u : ℝ) + j ≤ 4 * i := by linarith only [hu', hj]
    change _ ≤ -e * u + -e * j
    linarith only [mul_le_mul_of_nonneg_left hij he.le,
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_left hlower (mul_pos hc h₂).le]

end SquareIce.RaySpinka.SelectedZero
