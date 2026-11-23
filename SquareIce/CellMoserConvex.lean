import Mathlib

/-!
# The even-power convex test used by the joined-cell Moser iteration

For `k = 2*n`, this file proves the all-real inequality labelled `qconv` in
`main.tex`.  The positive-part shift and the subtracted linear term are literal;
there is no smoothness or probabilistic hypothesis.  Only the even powers used
by the iteration `k = 2,4,8,...` are treated.
-/

namespace SquareIce.CellMoserConvex

open scoped BigOperators

/-- The positive-part shift `w_b(t) = t_+ + b` from the finite-graph iteration. -/
def shift (b t : ℝ) : ℝ := max t 0 + b

/-- `Phi` at the even exponent `k = 2*n`, including its normalization at zero. -/
def phi (n : ℕ) (b t : ℝ) : ℝ :=
  shift b t ^ (2 * n) - b ^ (2 * n) -
    (2 * n : ℝ) * b ^ (2 * n - 1) * max t 0

/-- The one-sided derivative of `phi`; the expression is continuous at `t = 0`. -/
noncomputable def phiDeriv (n : ℕ) (b t : ℝ) : ℝ :=
  if 0 < t then
    (2 * n : ℝ) * (shift b t ^ (2 * n - 1) - b ^ (2 * n - 1))
  else 0

/-- The squared half-power increment on the right of `qconv`. -/
def halfPowerIncrementSq (n : ℕ) (b s t : ℝ) : ℝ :=
  (shift b s ^ n - shift b t ^ n) ^ 2

lemma shift_nonneg {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 ≤ shift b t := by
  unfold shift
  positivity

lemma shift_pos {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 < shift b t := by
  unfold shift
  positivity

@[simp] lemma shift_zero (b : ℝ) : shift b 0 = b := by simp [shift]

lemma shift_of_nonpos {t : ℝ} (ht : t ≤ 0) (b : ℝ) : shift b t = b := by
  simp [shift, max_eq_right ht]

lemma shift_of_nonneg {t : ℝ} (ht : 0 ≤ t) (b : ℝ) : shift b t = t + b := by
  simp [shift, max_eq_left ht]

/-- The tangent defect of `A^n` at `B`.  Its nonnegativity is the scalar heart
of the stronger `qconv` inequality. -/
def tangentPowDefect (n : ℕ) (A B : ℝ) : ℝ :=
  A ^ n + (n - 1 : ℝ) * B ^ n - (n : ℝ) * A * B ^ (n - 1)

lemma tangentPowDefect_succ (n : ℕ) (A B : ℝ) :
    tangentPowDefect (n + 1) A B =
      A * tangentPowDefect n A B + (n : ℝ) * B ^ (n - 1) * (A - B) ^ 2 := by
  cases n with
  | zero => simp [tangentPowDefect]
  | succ n =>
      simp only [tangentPowDefect, pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

lemma tangentPowDefect_nonneg (n : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ tangentPowDefect n A B := by
  induction n with
  | zero => simp [tangentPowDefect]
  | succ n ih =>
      rw [tangentPowDefect_succ]
      exact add_nonneg (mul_nonneg hA ih)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hB (n - 1)))
          (sq_nonneg (A - B)))

/-- The exact difference between the full-power Bregman defect and the squared
half-power increment. -/
lemma bregman_sub_halfPowerIncrementSq (n : ℕ) (A B : ℝ) :
    A ^ (2 * n) - B ^ (2 * n) - (2 * n : ℝ) * B ^ (2 * n - 1) * (A - B) -
        (A ^ n - B ^ n) ^ 2 =
      2 * B ^ n * tangentPowDefect n A B := by
  have hA : A ^ (2 * n) = (A ^ n) ^ 2 := by
    rw [show 2 * n = n * 2 by omega, pow_mul]
  have hB : B ^ (2 * n) = (B ^ n) ^ 2 := by
    rw [show 2 * n = n * 2 by omega, pow_mul]
  have hBfac : B ^ (2 * n - 1) = B ^ n * B ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  cases n with
  | zero => simp [tangentPowDefect]
  | succ n =>
      rw [hA, hB, hBfac]
      simp only [tangentPowDefect, pow_succ, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
      ring

lemma phiDeriv_of_nonneg (n : ℕ) {b t : ℝ} (_hb : 0 < b) (ht : 0 ≤ t) :
    phiDeriv n b t =
      (2 * n : ℝ) * (shift b t ^ (2 * n - 1) - b ^ (2 * n - 1)) := by
  by_cases hpos : 0 < t
  · simp [phiDeriv, hpos]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hpos) ht
    subst t
    simp [phiDeriv]

/-- `qconv` when both arguments are nonnegative. -/
lemma qconv_of_nonneg (n : ℕ) {b s t : ℝ}
    (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    halfPowerIncrementSq n b s t ≤
      phi n b s - phi n b t - phiDeriv n b t * (s - t) := by
  have hd := phiDeriv_of_nonneg n hb ht
  have hA : 0 ≤ s + b := by linarith
  have hB : 0 ≤ t + b := by linarith
  have hp := tangentPowDefect_nonneg n hA hB
  have hmul : 0 ≤ 2 * (t + b) ^ n * tangentPowDefect n (s + b) (t + b) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB n)) hp
  have hid := bregman_sub_halfPowerIncrementSq n (s + b) (t + b)
  rw [hd]
  simp only [phi, halfPowerIncrementSq, shift_of_nonneg, hs, ht,
    max_eq_left hs, max_eq_left ht]
  nlinarith

/-- The exact even-power `qconv`, for all real arguments. -/
theorem qconv_even (n : ℕ) {b s t : ℝ} (hb : 0 < b) :
    halfPowerIncrementSq n b s t ≤
      phi n b s - phi n b t - phiDeriv n b t * (s - t) := by
  by_cases hs : 0 ≤ s
  · by_cases ht : 0 ≤ t
    · exact qconv_of_nonneg n hb hs ht
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have hmain := qconv_of_nonneg n hb hs (le_refl 0)
      simpa [phi, phiDeriv, halfPowerIncrementSq, shift_of_nonpos ht',
        max_eq_right ht', ht', shift_zero] using hmain
  · have hs' : s ≤ 0 := le_of_not_ge hs
    by_cases ht : 0 ≤ t
    · have hmain := qconv_of_nonneg n hb (le_refl 0) ht
      have hder : 0 ≤ phiDeriv n b t := by
        rw [phiDeriv_of_nonneg n hb ht]
        have hpow : b ^ (2 * n - 1) ≤ shift b t ^ (2 * n - 1) := by
          apply pow_le_pow_left₀ (le_of_lt hb)
          unfold shift
          linarith [le_max_right t 0]
        positivity
      have hcomparison :
          phi n b s - phi n b t - phiDeriv n b t * (s - t) ≥
            phi n b 0 - phi n b t - phiDeriv n b t * (0 - t) := by
        have hsphi : phi n b s = phi n b 0 := by
          simp [phi, shift_of_nonpos hs', max_eq_right hs']
        rw [hsphi]
        nlinarith [mul_nonneg hder (neg_nonneg.mpr hs')]
      have hbase : halfPowerIncrementSq n b s t ≤
          phi n b 0 - phi n b t - phiDeriv n b t * (0 - t) := by
        simpa [halfPowerIncrementSq, shift_of_nonpos hs', shift_zero] using hmain
      exact hbase.trans hcomparison
    · have ht' : t ≤ 0 := le_of_not_ge ht
      simp [phi, phiDeriv, halfPowerIncrementSq, shift_of_nonpos hs',
        shift_of_nonpos ht', max_eq_right hs', max_eq_right ht']


/-! ## From the scalar estimate to a finite invariant generator

No reversibility of the full matrix is required: zero row sums and the stated
weighted column invariance are enough.  Off-diagonal nonnegativity is used only
after the diagonal terms have vanished identically.
-/

variable {ι : Type*} [Fintype ι]

/-- A finite matrix applied to increments of `f`. -/
def generatorIncrement (L : ι → ι → ℝ) (f : ι → ℝ) (x : ι) : ℝ :=
  ∑ y, L x y * (f y - f x)

/-- The off-diagonal part of a matrix. -/
def offDiag [DecidableEq ι] (L : ι → ι → ℝ) (x y : ι) : ℝ :=
  if x = y then 0 else L x y

omit [Fintype ι] in
@[simp] lemma offDiag_self [DecidableEq ι] (L : ι → ι → ℝ) (x : ι) :
    offDiag L x x = 0 := by simp [offDiag]

omit [Fintype ι] in
lemma offDiag_of_ne [DecidableEq ι] (L : ι → ι → ℝ) {x y : ι} (hxy : x ≠ y) :
    offDiag L x y = L x y := by simp [offDiag, hxy]

omit [Fintype ι] in
lemma offDiag_nonneg [DecidableEq ι] (L : ι → ι → ℝ)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y) (x y : ι) : 0 ≤ offDiag L x y := by
  by_cases hxy : x = y
  · subst y; simp
  · exact (offDiag_of_ne L hxy).symm ▸ hL x y hxy

/-- The weighted Bregman sum for arbitrary values `Phi`, `D`, and `f`; here
`D x` already denotes the derivative at `f x`. -/
def weightedBregmanSum (m : ι → ℝ) (L : ι → ι → ℝ) (Phi D : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, m x * L x y *
    (Phi y - Phi x - D x * (f y - f x))

/-- The corresponding half-power energy, written in the generator's orientation. -/
def weightedHalfPowerSum (n : ℕ) (b : ℝ) (m : ι → ℝ) (L : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, m x * L x y * halfPowerIncrementSq n b (f y) (f x)

lemma weighted_sum_row_zero (m : ι → ℝ) (L : ι → ι → ℝ)
    (hrow : ∀ x, ∑ y, L x y = 0) (H : ι → ℝ) :
    (∑ x, ∑ y, m x * L x y * H x) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  calc
    (∑ y, m x * L x y * H x) = m x * H x * ∑ y, L x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = 0 := by rw [hrow x, mul_zero]

lemma weighted_sum_col_zero (m : ι → ℝ) (L : ι → ι → ℝ)
    (hcol : ∀ y, ∑ x, m x * L x y = 0) (H : ι → ℝ) :
    (∑ x, ∑ y, m x * L x y * H y) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y hy
  calc
    (∑ x, m x * L x y * H y) = H y * ∑ x, m x * L x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = 0 := by rw [hcol y, mul_zero]

/-- Exact invariance identity behind the generator form of `qconv`. -/
theorem weightedBregmanSum_eq_generatorPairing (m : ι → ℝ) (L : ι → ι → ℝ)
    (Phi D : ι → ℝ) (f : ι → ℝ)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, m x * L x y = 0) :
    weightedBregmanSum m L Phi D f =
      -∑ x, m x * D x * generatorIncrement L f x := by
  have hΦy := weighted_sum_col_zero m L hcol Phi
  have hΦx := weighted_sum_row_zero m L hrow Phi
  have hsplit : weightedBregmanSum m L Phi D f =
      (∑ x, ∑ y, m x * L x y * Phi y) -
        (∑ x, ∑ y, m x * L x y * Phi x) -
        ∑ x, ∑ y, m x * L x y * D x * (f y - f x) := by
    simp only [weightedBregmanSum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [hsplit, hΦy, hΦx, sub_zero, zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [generatorIncrement, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ring

lemma weightedBregmanSum_offDiag [DecidableEq ι] (n : ℕ) (b : ℝ)
    (m : ι → ℝ) (L : ι → ι → ℝ) (f : ι → ℝ) :
    weightedBregmanSum m L (fun x => phi n b (f x))
        (fun x => phiDeriv n b (f x)) f =
      weightedBregmanSum m (offDiag L) (fun x => phi n b (f x))
        (fun x => phiDeriv n b (f x)) f := by
  unfold weightedBregmanSum
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : x = y
  · subst y
    simp
  · rw [offDiag_of_ne L hxy]

lemma weightedHalfPowerSum_full_eq_offDiag [DecidableEq ι] (n : ℕ) (b : ℝ)
    (m : ι → ℝ) (L : ι → ι → ℝ) (f : ι → ℝ) :
    weightedHalfPowerSum n b m L f = weightedHalfPowerSum n b m (offDiag L) f := by
  unfold weightedHalfPowerSum
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : x = y
  · subst y
    simp [halfPowerIncrementSq]
  · rw [offDiag_of_ne L hxy]

/-- Lower bound for the joined finite-generator convex-test pairing.  The three
hypotheses are respectively the generator row-sum law, invariance of `m`, and
nonnegative jump rates.  No extra energy or regularity assumption is hidden. -/
theorem weightedHalfPowerSum_le_generatorPairing [DecidableEq ι]
    (n : ℕ) {b : ℝ} (hb : 0 < b) (m : ι → ℝ) (L : ι → ι → ℝ)
    (hm : ∀ x, 0 ≤ m x)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, m x * L x y = 0) (f : ι → ℝ) :
    weightedHalfPowerSum n b m (offDiag L) f ≤
      -∑ x, m x * phiDeriv n b (f x) * generatorIncrement L f x := by
  have hid := weightedBregmanSum_eq_generatorPairing m L
    (fun x => phi n b (f x)) (fun x => phiDeriv n b (f x)) f hrow hcol
  rw [weightedBregmanSum_offDiag n b] at hid
  rw [← hid]
  unfold weightedHalfPowerSum weightedBregmanSum
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  exact mul_le_mul_of_nonneg_left (qconv_even n hb)
    (mul_nonneg (hm x) (offDiag_nonneg L hL x y))

#print axioms tangentPowDefect_nonneg
#print axioms weightedBregmanSum_eq_generatorPairing
#print axioms weightedHalfPowerSum_le_generatorPairing
#print axioms qconv_even

end SquareIce.CellMoserConvex
