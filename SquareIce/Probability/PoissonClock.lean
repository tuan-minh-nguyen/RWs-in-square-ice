/-
Exact rate-two clock and nearest-neighbour moment interface for square ice.

The rate-two Poisson formulas through `tsum_nat_sq_rateTwoPoissonWeight` are
adapted from `LatticeProb/Prob/PoissonClock.lean` in
https://github.com/nitromannitol/Lattice-Probability
commit 0b6994229ccf31047ae7b654ecbec59496594700 (Apache-2.0,
Copyright 2026 Ahmed Bou-Rabee).  That file says these formulas were moved
from `manhattan-formalization`.  The Euclidean lattice/path interface and the
final clock-mixture bound are new here.

The paper's total jump rate is two.  Consequently its Green--Kubo proof uses
`|X_t| ≤ N_t` and `E[N_t²] = (2t)² + 2t`.  The theorem
`clockMixture_sqNorm_le` is the corresponding deterministic-path estimate;
constructing the actual quenched path law and applying Tonelli are separate
probabilistic dependencies and are not asserted in this file.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.ProdLp

open scoped BigOperators

namespace SquareIce

/-- The probability mass at `n` of a rate-two Poisson clock at time `t`. -/
noncomputable def rateTwoPoissonWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(2 * t)) * (2 * t) ^ n / (n.factorial : ℝ)

lemma rateTwoPoissonWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ rateTwoPoissonWeight t n := by
  have h₁ : (0 : ℝ) ≤ (2 * t) ^ n := pow_nonneg (by linarith) n
  have h₂ : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le h₁) h₂.le

lemma hasSum_rateTwoPoissonWeight (t : ℝ) : HasSum (rateTwoPoissonWeight t) 1 := by
  have h : HasSum (fun n : ℕ => (2 * t) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * t)
  have h₂ := h.mul_left (Real.exp (-(2 * t)))
  rw [← Real.exp_add] at h₂
  simp only [neg_add_cancel, Real.exp_zero] at h₂
  refine h₂.congr_fun fun n => ?_
  rw [rateTwoPoissonWeight]
  ring

lemma tsum_rateTwoPoissonWeight (t : ℝ) : ∑' n, rateTwoPoissonWeight t n = 1 :=
  (hasSum_rateTwoPoissonWeight t).tsum_eq

lemma summable_rateTwoPoissonWeight (t : ℝ) : Summable (rateTwoPoissonWeight t) :=
  (hasSum_rateTwoPoissonWeight t).summable

/-- One step of the Poisson recursion. -/
lemma rateTwoPoissonWeight_succ_mul (t : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1) =
      2 * t * rateTwoPoissonWeight t n := by
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [rateTwoPoissonWeight, rateTwoPoissonWeight, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma summable_nat_mul_rateTwoPoissonWeight (t : ℝ) :
    Summable fun n : ℕ => (n : ℝ) * rateTwoPoissonWeight t n := by
  refine (summable_nat_add_iff 1).1 ?_
  refine ((summable_rateTwoPoissonWeight t).mul_left (2 * t)).congr fun n => ?_
  rw [← rateTwoPoissonWeight_succ_mul t n]
  push_cast
  ring

/-- Exact mean of the rate-two clock. -/
lemma tsum_nat_mul_rateTwoPoissonWeight (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) * rateTwoPoissonWeight t n = 2 * t := by
  rw [(summable_nat_mul_rateTwoPoissonWeight t).tsum_eq_zero_add]
  have h₀ : ((0 : ℕ) : ℝ) * rateTwoPoissonWeight t 0 = 0 := by simp
  rw [h₀, zero_add]
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * rateTwoPoissonWeight t (n + 1) =
      2 * t * rateTwoPoissonWeight t n := by
    intro n
    rw [← rateTwoPoissonWeight_succ_mul t n]
    push_cast
    ring
  rw [tsum_congr hterm, tsum_mul_left, tsum_rateTwoPoissonWeight, mul_one]

lemma summable_nat_sq_mul_rateTwoPoissonWeight (t : ℝ) :
    Summable fun n : ℕ => (n : ℝ) ^ 2 * rateTwoPoissonWeight t n := by
  refine (summable_nat_add_iff 1).1 ?_
  refine (((summable_nat_mul_rateTwoPoissonWeight t).add
    (summable_rateTwoPoissonWeight t)).mul_left (2 * t)).congr fun n => ?_
  have h := rateTwoPoissonWeight_succ_mul t n
  have heq : ((n + 1 : ℕ) : ℝ) ^ 2 * rateTwoPoissonWeight t (n + 1) =
      ((n : ℝ) + 1) * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
    push_cast
    ring
  rw [heq, h]
  ring

/-- Exact second moment of the rate-two clock, with the paper's normalization. -/
lemma tsum_nat_sq_mul_rateTwoPoissonWeight (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * rateTwoPoissonWeight t n = (2 * t) ^ 2 + 2 * t := by
  rw [(summable_nat_sq_mul_rateTwoPoissonWeight t).tsum_eq_zero_add]
  have h₀ : ((0 : ℕ) : ℝ) ^ 2 * rateTwoPoissonWeight t 0 = 0 := by simp
  rw [h₀, zero_add]
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * rateTwoPoissonWeight t (n + 1) =
      2 * t * ((n : ℝ) * rateTwoPoissonWeight t n) +
        2 * t * rateTwoPoissonWeight t n := by
    intro n
    have h := rateTwoPoissonWeight_succ_mul t n
    have heq : ((n + 1 : ℕ) : ℝ) ^ 2 * rateTwoPoissonWeight t (n + 1) =
        ((n : ℝ) + 1) * (((n : ℝ) + 1) * rateTwoPoissonWeight t (n + 1)) := by
      push_cast
      ring
    rw [heq, h]
    ring
  rw [tsum_congr hterm, Summable.tsum_add
    ((summable_nat_mul_rateTwoPoissonWeight t).mul_left (2 * t))
    ((summable_rateTwoPoissonWeight t).mul_left (2 * t)), tsum_mul_left, tsum_mul_left,
    tsum_nat_mul_rateTwoPoissonWeight, tsum_rateTwoPoissonWeight]
  ring

/-! ## Unit-step paths on the paper's square lattice -/

/-- Squared Euclidean displacement, without taking a square root. -/
def sqNorm (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2

lemma sqNorm_nonneg (x : ℤ × ℤ) : 0 ≤ sqNorm x := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Embed integer lattice points with the Euclidean (`L²`) product norm. -/
def euclideanEmbed (x : ℤ × ℤ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 ((x.1 : ℝ), (x.2 : ℝ))

lemma euclideanEmbed_add (x y : ℤ × ℤ) :
    euclideanEmbed (x + y) = euclideanEmbed x + euclideanEmbed y := by
  rw [WithLp.ext_iff]
  ext <;> simp [euclideanEmbed]

lemma euclideanEmbed_sub (x y : ℤ × ℤ) :
    euclideanEmbed (x - y) = euclideanEmbed x - euclideanEmbed y := by
  rw [WithLp.ext_iff]
  ext <;> simp [euclideanEmbed]

lemma euclideanEmbed_zero : euclideanEmbed 0 = 0 := by
  rw [WithLp.ext_iff]
  ext <;> simp [euclideanEmbed]

lemma euclideanEmbed_norm_sq (x : ℤ × ℤ) : ‖euclideanEmbed x‖ ^ 2 = sqNorm x := by
  simp [euclideanEmbed, sqNorm, WithLp.prod_norm_sq_eq_of_L2]

/-- A path starts at zero and every increment has Euclidean length one. -/
def IsUnitStepPath (Y : ℕ → ℤ × ℤ) : Prop :=
  Y 0 = 0 ∧ ∀ n, sqNorm (Y (n + 1) - Y n) = 1

lemma unitStep_increment_norm {Y : ℕ → ℤ × ℤ} (hY : IsUnitStepPath Y) (n : ℕ) :
    ‖euclideanEmbed (Y (n + 1)) - euclideanEmbed (Y n)‖ = 1 := by
  have hsq : ‖euclideanEmbed (Y (n + 1)) - euclideanEmbed (Y n)‖ ^ 2 = 1 := by
    rw [← euclideanEmbed_sub, euclideanEmbed_norm_sq]
    exact hY.2 n
  nlinarith [norm_nonneg (euclideanEmbed (Y (n + 1)) - euclideanEmbed (Y n))]

/-- After `n` nearest-neighbour steps, Euclidean displacement is at most `n`. -/
lemma norm_euclideanEmbed_path_le {Y : ℕ → ℤ × ℤ} (hY : IsUnitStepPath Y) (n : ℕ) :
    ‖euclideanEmbed (Y n)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp [hY.1, euclideanEmbed_zero]
  | succ n ih =>
      have hdecomp : euclideanEmbed (Y (n + 1)) =
          euclideanEmbed (Y n) +
            (euclideanEmbed (Y (n + 1)) - euclideanEmbed (Y n)) := by abel
      rw [hdecomp, Nat.cast_add, Nat.cast_one]
      exact (norm_add_le _ _).trans (add_le_add ih (le_of_eq (unitStep_increment_norm hY n)))

lemma sqNorm_path_le {Y : ℕ → ℤ × ℤ} (hY : IsUnitStepPath Y) (n : ℕ) :
    sqNorm (Y n) ≤ (n : ℝ) ^ 2 := by
  rw [← euclideanEmbed_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)).2 (norm_euclideanEmbed_path_le hY n)

/-- The second moment obtained by mixing a fixed unit-step path over the
rate-two clock is at most `(2t)²+2t`.  This is the pathwise content of the
paper's bound `E |X_t|² ≤ E N_t² = 4t²+2t`. -/
theorem clockMixture_sqNorm_le {t : ℝ} (ht : 0 ≤ t) (Y : ℕ → ℤ × ℤ)
    (hY : IsUnitStepPath Y) :
    (∑' n : ℕ, rateTwoPoissonWeight t n * sqNorm (Y n)) ≤ (2 * t) ^ 2 + 2 * t := by
  have hterm (n : ℕ) : rateTwoPoissonWeight t n * sqNorm (Y n) ≤
      (n : ℝ) ^ 2 * rateTwoPoissonWeight t n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sqNorm_path_le hY n) (rateTwoPoissonWeight_nonneg ht n)
  have hnn (n : ℕ) : 0 ≤ rateTwoPoissonWeight t n * sqNorm (Y n) :=
    mul_nonneg (rateTwoPoissonWeight_nonneg ht n) (sqNorm_nonneg _)
  have hsum : Summable fun n : ℕ => rateTwoPoissonWeight t n * sqNorm (Y n) :=
    Summable.of_nonneg_of_le hnn hterm (summable_nat_sq_mul_rateTwoPoissonWeight t)
  rw [← tsum_nat_sq_mul_rateTwoPoissonWeight t]
  exact Summable.tsum_le_tsum hterm hsum (summable_nat_sq_mul_rateTwoPoissonWeight t)

end SquareIce
