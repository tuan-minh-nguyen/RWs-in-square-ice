import SquareIce.Analysis.FirstFamilyB1A2

/-
Provenance: the quotient estimates and lower-order symbol bounds were drafted
as `.ultramath/smwq7ag31/m8/FirstFamilyB1A2Bounds.lean` by member m8 of that
earlier swarm.  Member m3 of `smwq89bh2` repaired the two failing third-order
pure bounds, proved both missing third-order mixed bounds, and added the
aggregate iterated-derivative interface.
-/

/-!
# Uniform bounds for the transverse quotient and the literal `b₁ A₂` symbol

The quotient estimates keep the factor `N/Q` until its bound by one has been
used.  Only then is `c |θ|² ≤ Q` inserted.  This avoids replacing the
unbounded numerator `N = μ + 2 - 2 cos y` by a spurious mass-independent
constant.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section
open Transverse

private lemma abs_div_real_pow_le_b1A2 {z A q c r : ℝ}
    (hz : |z| ≤ A) (hc : 0 < c) (hr : 0 < r) (hq : c * r ^ 2 ≤ q) (k : ℕ) :
    |z / q ^ k| ≤ A / (c * r ^ 2) ^ k := by
  have hA : 0 ≤ A := (abs_nonneg z).trans hz
  have hcr : 0 < c * r ^ 2 := mul_pos hc (sq_pos_of_pos hr)
  have hq0 : 0 < q := hcr.trans_le hq
  have hqk : (c * r ^ 2) ^ k ≤ q ^ k := by gcongr
  rw [abs_div, abs_pow, abs_of_pos hq0]
  calc
    |z| / q ^ k ≤ A / q ^ k := by gcongr
    _ ≤ A / (c * r ^ 2) ^ k := by gcongr

private lemma abs_two_lambdaD1_sq_le (x y : ℝ) :
    |2 * lambdaD1 x ^ 2| ≤ 2 * (2 * frequencyRadius x y) ^ 2 := by
  rw [abs_mul, abs_pow, abs_two]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg (lambdaD1 x)) (abs_lambdaD1_le_radius x y) 2)
      (by norm_num : (0 : ℝ) ≤ 2)

private lemma abs_lambdaD1_lambdaD2_le (x y : ℝ) :
    |lambdaD1 x * lambdaD2 x| ≤ (2 * frequencyRadius x y) * 2 := by
  rw [abs_mul]
  exact mul_le_mul (abs_lambdaD1_le_radius x y) (abs_lambdaD2_le x)
    (abs_nonneg _) (mul_nonneg (by norm_num) (frequencyRadius_nonneg x y))

private lemma abs_lambdaD1_pow_le (x y : ℝ) (k : ℕ) :
    |lambdaD1 x ^ k| ≤ (2 * frequencyRadius x y) ^ k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_lambdaD1_le_radius x y) k

/-- The crucial cancellation `N/Q ≤ 1`, followed by the lower bound on `Q`. -/
private lemma abs_numerator_mul_div_succ_pow_le {N z A q c r : ℝ}
    (hN : 0 ≤ N) (hNq : N ≤ q) (hz : |z| ≤ A)
    (hc : 0 < c) (hr : 0 < r) (hq : c * r ^ 2 ≤ q) (k : ℕ) :
    |N * z / q ^ (k + 1)| ≤ A / (c * r ^ 2) ^ k := by
  have hA : 0 ≤ A := (abs_nonneg z).trans hz
  have hcr : 0 < c * r ^ 2 := mul_pos hc (sq_pos_of_pos hr)
  have hq0 : 0 < q := hcr.trans_le hq
  have hdiv0 : 0 ≤ N / q := div_nonneg hN hq0.le
  have hdiv1 : N / q ≤ 1 := (div_le_one hq0).2 hNq
  have hpow : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have hzn : |z| / q ^ k ≤ A / q ^ k :=
    div_le_div_of_nonneg_right hz hpow
  have hbase : |N * z / q ^ (k + 1)| ≤ A / q ^ k := by
    calc
      |N * z / q ^ (k + 1)| = (N / q) * (|z| / q ^ k) := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hq0, abs_of_nonneg hN]
        field_simp [hq0.ne'] <;> ring
      _ ≤ 1 * (A / q ^ k) := by
        exact mul_le_mul hdiv1 hzn (div_nonneg (abs_nonneg z) hpow) zero_le_one
      _ = A / q ^ k := one_mul _
  calc
    |N * z / q ^ (k + 1)| ≤ A / q ^ k := hbase
    _ ≤ A / (c * r ^ 2) ^ k := by
      have hqk : (c * r ^ 2) ^ k ≤ q ^ k := by gcongr
      gcongr

private lemma div_square_le_div_cube_mul_b1A2 {A c r R : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r) (hrR : r ≤ R) :
    A / (c * r ^ 2) ≤ A * R / (c * r ^ 3) := by
  have h2 : 0 < c * r ^ 2 := by positivity
  have h3 : 0 < c * r ^ 3 := by positivity
  rw [div_le_div_iff₀ h2 h3]
  calc
    A * (c * r ^ 3) = (A * r) * (c * r ^ 2) := by ring
    _ ≤ (A * R) * (c * r ^ 2) := by gcongr
    _ = A * R * (c * r ^ 2) := by ring

lemma norm_firstFamilyB1A2Poly_le (x y : ℝ) :
    ‖firstFamilyB1A2Poly x y‖ ≤ 2 := by
  rw [firstFamilyB1A2Poly, norm_mul, norm_unitExp, one_mul]
  exact norm_unitExp_add_one_le y

lemma norm_firstFamilyB1A2PolyX_le (x y : ℝ) :
    ‖firstFamilyB1A2PolyX x y‖ ≤ 2 := by
  simpa [firstFamilyB1A2PolyX, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

lemma norm_firstFamilyB1A2PolyX2_le (x y : ℝ) :
    ‖firstFamilyB1A2PolyX2 x y‖ ≤ 2 := by
  simpa [firstFamilyB1A2PolyX2, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

lemma norm_firstFamilyB1A2PolyX3_le (x y : ℝ) :
    ‖firstFamilyB1A2PolyX3 x y‖ ≤ 2 := by
  simpa [firstFamilyB1A2PolyX3, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

@[simp] lemma norm_firstFamilyB1A2PolyY (x y : ℝ) :
    ‖firstFamilyB1A2PolyY x y‖ = 1 := by
  simp [firstFamilyB1A2PolyY, norm_mul, norm_unitExp]

@[simp] lemma norm_firstFamilyB1A2PolyY2 (x y : ℝ) :
    ‖firstFamilyB1A2PolyY2 x y‖ = 1 := by
  simp [firstFamilyB1A2PolyY2, norm_mul, norm_unitExp]

@[simp] lemma norm_firstFamilyB1A2PolyY3 (x y : ℝ) :
    ‖firstFamilyB1A2PolyY3 x y‖ = 1 := by
  simp [firstFamilyB1A2PolyY3, norm_mul, norm_unitExp]

@[simp] lemma norm_firstFamilyB1A2PolyXY (x y : ℝ) :
    ‖firstFamilyB1A2PolyXY x y‖ = 1 := by
  simp [firstFamilyB1A2PolyXY, norm_mul, norm_unitExp]

@[simp] lemma norm_firstFamilyB1A2PolyX2Y (x y : ℝ) :
    ‖firstFamilyB1A2PolyX2Y x y‖ = 1 := by
  simp [firstFamilyB1A2PolyX2Y, norm_mul, norm_unitExp]

@[simp] lemma norm_firstFamilyB1A2PolyXY2 (x y : ℝ) :
    ‖firstFamilyB1A2PolyXY2 x y‖ = 1 := by
  simp [firstFamilyB1A2PolyXY2, norm_mul, norm_unitExp]

lemma abs_one_sub_transverseMassQuotient_le_one {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    |1 - transverseMassQuotient μ x y| ≤ 1 := by
  have h0 := transverseMassQuotient_nonneg hμ x y
  have h1 := transverseMassQuotient_le_one hμ x y
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The literal mixed symbol is bounded by `2`, uniformly in mass and frequency. -/
theorem norm_firstFamilyB1A2_le_two {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖firstFamilyB1A2 μ x y‖ ≤ 2 := by
  rw [firstFamilyB1A2_eq_factor hμ, firstFamilyB1A2Factor, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    ‖firstFamilyB1A2Poly x y‖ * |1 - transverseMassQuotient μ x y| ≤ 2 * 1 :=
      mul_le_mul (norm_firstFamilyB1A2Poly_le x y)
        (abs_one_sub_transverseMassQuotient_le_one hμ x y) (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

/-- Uniform first `x` bound for `K = N/Q`. -/
theorem abs_transverseMassQuotientX_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientX μ x y| ≤
      (2 * (4 / Real.pi ^ 2)⁻¹) / frequencyRadius x y := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have h1 := abs_numerator_mul_div_succ_pow_le hN hNq
    (abs_lambdaD1_le_radius x y) hc hr hq 1
  simp only [Nat.reduceAdd, pow_one] at h1
  change |N * lambdaD1 x / q ^ 2| ≤ (2 * r) / (c * r ^ 2) at h1
  change |-N * lambdaD1 x / q ^ 2| ≤ (2 * c⁻¹) / r
  calc
    |-N * lambdaD1 x / q ^ 2| ≤ (2 * r) / (c * r ^ 2) := by
      simpa only [neg_mul, neg_div, abs_neg, pow_one] using h1
    _ = (2 * c⁻¹) / r := by field_simp [hc.ne', hr.ne'] <;> ring

/-- Uniform second `x` bound for `K`. -/
theorem abs_transverseMassQuotientX2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientX2 μ x y| ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have h1 := abs_numerator_mul_div_succ_pow_le hN hNq (abs_lambdaD2_le x) hc hr hq 1
  have h2 := abs_numerator_mul_div_succ_pow_le hN hNq
    (abs_two_lambdaD1_sq_le x y) hc hr hq 2
  simp only [Nat.reduceAdd, pow_one] at h1 h2
  change |N * lambdaD2 x / q ^ 2| ≤ 2 / (c * r ^ 2) at h1
  change |N * (2 * lambdaD1 x ^ 2) / q ^ 3| ≤
    (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 at h2
  have h2' : |2 * N * lambdaD1 x ^ 2 / q ^ 3| ≤
      (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 := by
    convert h2 using 1 <;> ring
  change |-N * lambdaD2 x / q ^ 2 + 2 * N * lambdaD1 x ^ 2 / q ^ 3| ≤
    (2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2
  calc
    _ ≤ |-N * lambdaD2 x / q ^ 2| + |2 * N * lambdaD1 x ^ 2 / q ^ 3| := abs_add_le _ _
    _ ≤ 2 / (c * r ^ 2) + (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 := by
      apply add_le_add
      · simpa only [neg_mul, neg_div, abs_neg, pow_one] using h1
      · exact h2'
    _ = (2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2 := by
      field_simp [hc.ne', hr.ne'] <;> ring

/-- Uniform first `y` bound for `K`. -/
theorem abs_transverseMassQuotientY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientY μ x y| ≤
      (4 * (4 / Real.pi ^ 2)⁻¹) / frequencyRadius x y := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have h1 := abs_div_real_pow_le_b1A2 (abs_lambdaD1_le_radius y x) hc hr hq 1
  have hr' : |lambdaD1 y| ≤ 2 * r := by
    have h := abs_lambdaD1_le_radius y x
    rwa [frequencyRadius_comm] at h
  have h1' := abs_div_real_pow_le_b1A2 hr' hc hr hq 1
  have h2 := abs_numerator_mul_div_succ_pow_le hN hNq hr' hc hr hq 1
  simp only [Nat.reduceAdd, pow_one] at h2
  change |N * lambdaD1 y / q ^ 2| ≤ (2 * r) / (c * r ^ 2) at h2
  change |lambdaD1 y / q - N * lambdaD1 y / q ^ 2| ≤ (4 * c⁻¹) / r
  calc
    _ ≤ |lambdaD1 y / q| + |N * lambdaD1 y / q ^ 2| := abs_sub _ _
    _ ≤ (2 * r) / (c * r ^ 2) + (2 * r) / (c * r ^ 2) := by
      apply add_le_add
      · simpa only [pow_one] using h1'
      · simpa only [pow_one] using h2
    _ = (4 * c⁻¹) / r := by field_simp [hc.ne', hr.ne'] <;> ring

/-- Uniform mixed `(1,1)` bound for `K`. -/
theorem abs_transverseMassQuotientXY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientXY μ x y| ≤
      (12 * (4 / Real.pi ^ 2)⁻¹ ^ 2) / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy : |lambdaD1 y| ≤ 2 * r := by
    have h := abs_lambdaD1_le_radius y x
    rwa [frequencyRadius_comm] at h
  have hprod : |lambdaD1 y * lambdaD1 x| ≤ (2 * r) * (2 * r) := by
    rw [abs_mul]
    exact mul_le_mul hLy hLx (abs_nonneg _) (by positivity)
  have h1 := abs_div_real_pow_le_b1A2 hprod hc hr hq 2
  have hprod' : |2 * lambdaD1 x * lambdaD1 y| ≤ 2 * (2 * r) * (2 * r) := by
    calc
      |2 * lambdaD1 x * lambdaD1 y| = 2 * (|lambdaD1 x| * |lambdaD1 y|) := by
        simp only [abs_mul]
        norm_num
        ring
      _ ≤ 2 * ((2 * r) * (2 * r)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hLx hLy (abs_nonneg _) (by positivity)
      _ = 2 * (2 * r) * (2 * r) := by ring
  have h2 := abs_numerator_mul_div_succ_pow_le hN hNq hprod' hc hr hq 2
  simp only [Nat.reduceAdd, pow_one] at h2
  change |N * (2 * lambdaD1 x * lambdaD1 y) / q ^ 3| ≤
    (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 at h2
  have h2' : |2 * N * lambdaD1 x * lambdaD1 y / q ^ 3| ≤
      (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 := by
    convert h2 using 1 <;> ring
  change |-lambdaD1 y * lambdaD1 x / q ^ 2 + 2 * N * lambdaD1 x * lambdaD1 y / q ^ 3| ≤
    (12 * c⁻¹ ^ 2) / r ^ 2
  calc
    _ ≤ |-lambdaD1 y * lambdaD1 x / q ^ 2| + |2 * N * lambdaD1 x * lambdaD1 y / q ^ 3| :=
      abs_add_le _ _
    _ ≤ ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 := by
      apply add_le_add
      · simpa only [neg_mul, neg_div, abs_neg] using h1
      · exact h2'
    _ = (12 * c⁻¹ ^ 2) / r ^ 2 := by field_simp [hc.ne', hr.ne'] <;> ring


private lemma abs_const_mul_le {a z A : ℝ} (ha : 0 ≤ a) (hz : |z| ≤ A) :
    |a * z| ≤ a * A := by
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hz ha

private lemma abs_mul_le_mul_b1A2 {z w A B : ℝ}
    (hz : |z| ≤ A) (hw : |w| ≤ B) (hA : 0 ≤ A) :
    |z * w| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hz hw (abs_nonneg _) hA

/-- Uniform third `x` bound for `K`. -/
theorem abs_transverseMassQuotientX3_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientX3 μ x y| ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        24 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hz2 : |6 * lambdaD2 x * lambdaD1 x| ≤ 6 * 2 * (2 * r) := by
    have hp := abs_mul_le_mul_b1A2 (abs_lambdaD2_le x) (abs_lambdaD1_le_radius x y)
      (by norm_num : (0 : ℝ) ≤ 2)
    have hs := abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hp
    simpa only [mul_assoc] using hs
  have hz3 : |6 * lambdaD1 x ^ 3| ≤ 6 * (2 * r) ^ 3 := by
    exact abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) (abs_lambdaD1_pow_le x y 3)
  have h1 := abs_numerator_mul_div_succ_pow_le hN hNq (abs_lambdaD3_le x) hc hr hq 1
  have h2 := abs_numerator_mul_div_succ_pow_le hN hNq hz2 hc hr hq 2
  have h3 := abs_numerator_mul_div_succ_pow_le hN hNq hz3 hc hr hq 3
  simp only [Nat.reduceAdd, pow_one] at h1 h2 h3
  have h2' : |6 * N * lambdaD2 x * lambdaD1 x / q ^ 3| ≤
      (6 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 := by convert h2 using 1 <;> ring
  have h3' : |6 * N * lambdaD1 x ^ 3 / q ^ 4| ≤
      (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by convert h3 using 1 <;> ring
  change |-N * lambdaD3 x / q ^ 2 + 6 * N * lambdaD2 x * lambdaD1 x / q ^ 3 -
    6 * N * lambdaD1 x ^ 3 / q ^ 4| ≤
      (2 * R * c⁻¹ + 24 * c⁻¹ ^ 2 + 48 * c⁻¹ ^ 3) / r ^ 3
  have htri : |-N * lambdaD3 x / q ^ 2 + 6 * N * lambdaD2 x * lambdaD1 x / q ^ 3 -
      6 * N * lambdaD1 x ^ 3 / q ^ 4| ≤
      |-N * lambdaD3 x / q ^ 2| + |6 * N * lambdaD2 x * lambdaD1 x / q ^ 3| +
        |6 * N * lambdaD1 x ^ 3 / q ^ 4| := by
    have h3t := abs_sub (-N * lambdaD3 x / q ^ 2 + 6 * N * lambdaD2 x * lambdaD1 x / q ^ 3)
      (6 * N * lambdaD1 x ^ 3 / q ^ 4)
    have h12 := abs_add_le (-N * lambdaD3 x / q ^ 2)
      (6 * N * lambdaD2 x * lambdaD1 x / q ^ 3)
    linarith
  calc
    _ ≤ |-N * lambdaD3 x / q ^ 2| + |6 * N * lambdaD2 x * lambdaD1 x / q ^ 3| +
        |6 * N * lambdaD1 x ^ 3 / q ^ 4| := htri
    _ ≤ 2 / (c * r ^ 2) + (6 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by
      apply add_le_add
      · apply add_le_add
        · simpa only [neg_mul, neg_div, abs_neg] using h1
        · exact h2'
      · simpa only [neg_div, abs_neg] using h3'
    _ ≤ (2 * R) / (c * r ^ 3) + (6 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by
      have hb1 := div_square_le_div_cube_mul_b1A2 (by norm_num : (0 : ℝ) ≤ 2) hc hr hrR
      exact add_le_add (add_le_add hb1 (le_refl _)) (le_refl _)
    _ = (2 * R * c⁻¹ + 24 * c⁻¹ ^ 2 + 48 * c⁻¹ ^ 3) / r ^ 3 := by
      field_simp [hc.ne', hr.ne'] <;> ring

/-- Uniform second `y` bound for `K`. -/
theorem abs_transverseMassQuotientY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientY2 μ x y| ≤
      (4 * (4 / Real.pi ^ 2)⁻¹ + 16 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hsq : |2 * lambdaD1 y ^ 2| ≤ 2 * (2 * r) ^ 2 := by
    have h := abs_two_lambdaD1_sq_le y x
    rwa [frequencyRadius_comm] at h
  have h1 := abs_div_real_pow_le_b1A2 (abs_lambdaD2_le y) hc hr hq 1
  have h2 := abs_div_real_pow_le_b1A2 hsq hc hr hq 2
  have h3 := abs_numerator_mul_div_succ_pow_le hN hNq (abs_lambdaD2_le y) hc hr hq 1
  have h4 := abs_numerator_mul_div_succ_pow_le hN hNq hsq hc hr hq 2
  simp only [Nat.reduceAdd, pow_one] at h1 h3 h4
  have h4' : |2 * N * lambdaD1 y ^ 2 / q ^ 3| ≤
      (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 := by convert h4 using 1 <;> ring
  change |lambdaD2 y / q - 2 * lambdaD1 y ^ 2 / q ^ 2 - N * lambdaD2 y / q ^ 2 +
    2 * N * lambdaD1 y ^ 2 / q ^ 3| ≤ (4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2
  have htri : |lambdaD2 y / q - 2 * lambdaD1 y ^ 2 / q ^ 2 - N * lambdaD2 y / q ^ 2 +
      2 * N * lambdaD1 y ^ 2 / q ^ 3| ≤ |lambdaD2 y / q| + |2 * lambdaD1 y ^ 2 / q ^ 2| +
      |N * lambdaD2 y / q ^ 2| + |2 * N * lambdaD1 y ^ 2 / q ^ 3| := by
    have h4t := abs_add_le (lambdaD2 y / q - 2 * lambdaD1 y ^ 2 / q ^ 2 - N * lambdaD2 y / q ^ 2)
      (2 * N * lambdaD1 y ^ 2 / q ^ 3)
    have h3t := abs_sub (lambdaD2 y / q - 2 * lambdaD1 y ^ 2 / q ^ 2) (N * lambdaD2 y / q ^ 2)
    have h2t := abs_sub (lambdaD2 y / q) (2 * lambdaD1 y ^ 2 / q ^ 2)
    linarith
  calc
    _ ≤ |lambdaD2 y / q| + |2 * lambdaD1 y ^ 2 / q ^ 2| + |N * lambdaD2 y / q ^ 2| +
        |2 * N * lambdaD1 y ^ 2 / q ^ 3| := htri
    _ ≤ 2 / (c * r ^ 2) + (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 +
        2 / (c * r ^ 2) + (2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 2 := by
      exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4'
    _ = (4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2 := by
      field_simp [hc.ne', hr.ne'] <;> ring


set_option maxHeartbeats 800000 in
/-- Uniform third `y` bound for `K`. -/
theorem abs_transverseMassQuotientY3_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientY3 μ x y| ≤
      (4 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        48 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 96 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hL1 : |lambdaD1 y| ≤ 2 * r := by
    have h := abs_lambdaD1_le_radius y x
    rwa [frequencyRadius_comm] at h
  have hp21 : |lambdaD2 y * lambdaD1 y| ≤ 2 * (2 * r) :=
    abs_mul_le_mul_b1A2 (abs_lambdaD2_le y) hL1 (by norm_num)
  have hp12 : |lambdaD1 y * lambdaD2 y| ≤ (2 * r) * 2 :=
    abs_mul_le_mul_b1A2 hL1 (abs_lambdaD2_le y) (by positivity)
  have hpow3 : |lambdaD1 y ^ 3| ≤ (2 * r) ^ 3 := by
    have h := abs_lambdaD1_pow_le y x 3
    rwa [frequencyRadius_comm] at h
  have hz2 : |3 * lambdaD2 y * lambdaD1 y| ≤ 3 * 2 * (2 * r) := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 3) hp21
  have hz3 : |3 * lambdaD1 y * lambdaD2 y| ≤ 3 * (2 * r) * 2 := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 3) hp12
  have hz4 : |6 * lambdaD1 y ^ 3| ≤ 6 * (2 * r) ^ 3 :=
    abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hpow3
  have hz6 : |6 * lambdaD1 y * lambdaD2 y| ≤ 6 * (2 * r) * 2 := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hp12
  have hz7 : |6 * lambdaD1 y ^ 3| ≤ 6 * (2 * r) ^ 3 :=
    abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hpow3
  have h1 := abs_div_real_pow_le_b1A2 (abs_lambdaD3_le y) hc hr hq 1
  have h2 := abs_div_real_pow_le_b1A2 hz2 hc hr hq 2
  have h3 := abs_div_real_pow_le_b1A2 hz3 hc hr hq 2
  have h4 := abs_div_real_pow_le_b1A2 hz4 hc hr hq 3
  have h5 := abs_numerator_mul_div_succ_pow_le hN hNq (abs_lambdaD3_le y) hc hr hq 1
  have h6 := abs_numerator_mul_div_succ_pow_le hN hNq hz6 hc hr hq 2
  have h7 := abs_numerator_mul_div_succ_pow_le hN hNq hz7 hc hr hq 3
  simp only [Nat.reduceAdd, pow_one] at h1 h5 h6 h7
  let a := lambdaD3 y / q
  let b := 3 * lambdaD2 y * lambdaD1 y / q ^ 2
  let d := 3 * lambdaD1 y * lambdaD2 y / q ^ 2
  let e := 6 * lambdaD1 y ^ 3 / q ^ 3
  let f := N * lambdaD3 y / q ^ 2
  let g := 6 * N * lambdaD1 y * lambdaD2 y / q ^ 3
  let j := 6 * N * lambdaD1 y ^ 3 / q ^ 4
  have h6' : |g| ≤ (6 * (2 * r) * 2) / (c * r ^ 2) ^ 2 := by
    dsimp [g]
    convert h6 using 1 <;> ring
  have h7' : |j| ≤ (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by
    dsimp [j]
    convert h7 using 1 <;> ring
  change |a| ≤ 2 / (c * r ^ 2) at h1
  change |b| ≤ (3 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 at h2
  change |d| ≤ (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 at h3
  change |e| ≤ (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 at h4
  change |f| ≤ 2 / (c * r ^ 2) at h5
  change |a - b - d + e - f + g - j| ≤
    (4 * R * c⁻¹ + 48 * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3
  have htri : |a - b - d + e - f + g - j| ≤
      |a| + |b| + |d| + |e| + |f| + |g| + |j| := by
    have hj := abs_sub (a - b - d + e - f + g) j
    have hg := abs_add_le (a - b - d + e - f) g
    have hf := abs_sub (a - b - d + e) f
    have he := abs_add_le (a - b - d) e
    have hd := abs_sub (a - b) d
    have hb := abs_sub a b
    linarith
  have hb1 : 2 / (c * r ^ 2) ≤ (2 * R) / (c * r ^ 3) :=
    div_square_le_div_cube_mul_b1A2 (by norm_num) hc hr hrR
  calc
    _ ≤ |a| + |b| + |d| + |e| + |f| + |g| + |j| := htri
    _ ≤ 2 / (c * r ^ 2) + (3 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 + (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 +
        2 / (c * r ^ 2) + (6 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h1 h2) h3) h4) h5) h6') h7'
    _ ≤ (2 * R) / (c * r ^ 3) + (3 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 + (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 +
        (2 * R) / (c * r ^ 3) + (6 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) ^ 3) / (c * r ^ 2) ^ 3 := by linarith
    _ = (4 * R * c⁻¹ + 48 * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3 := by
      field_simp [hc.ne', hr.ne'] <;> ring


/-- Uniform mixed `(2,1)` bound for `K`. -/
theorem abs_transverseMassQuotientX2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientX2Y μ x y| ≤
      (12 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 64 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy : |lambdaD1 y| ≤ 2 * r := by
    have h := abs_lambdaD1_le_radius y x
    rwa [frequencyRadius_comm] at h
  have hp1 : |lambdaD1 y * lambdaD2 x| ≤ (2 * r) * 2 :=
    abs_mul_le_mul_b1A2 hLy (abs_lambdaD2_le x) (by positivity)
  have hp2 : |lambdaD2 x * lambdaD1 y| ≤ 2 * (2 * r) :=
    abs_mul_le_mul_b1A2 (abs_lambdaD2_le x) hLy (by norm_num)
  have hp3 : |lambdaD1 y * lambdaD1 x ^ 2| ≤ (2 * r) * (2 * r) ^ 2 :=
    abs_mul_le_mul_b1A2 hLy (abs_lambdaD1_pow_le x y 2) (by positivity)
  have hp4 : |lambdaD1 x ^ 2 * lambdaD1 y| ≤ (2 * r) ^ 2 * (2 * r) :=
    abs_mul_le_mul_b1A2 (abs_lambdaD1_pow_le x y 2) hLy (by positivity)
  have hz2 : |2 * lambdaD2 x * lambdaD1 y| ≤ 2 * 2 * (2 * r) := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 2) hp2
  have hz3 : |2 * lambdaD1 y * lambdaD1 x ^ 2| ≤ 2 * (2 * r) * (2 * r) ^ 2 := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 2) hp3
  have hz4 : |6 * lambdaD1 x ^ 2 * lambdaD1 y| ≤ 6 * (2 * r) ^ 2 * (2 * r) := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hp4
  have h1 := abs_div_real_pow_le_b1A2 hp1 hc hr hq 2
  have h2 := abs_numerator_mul_div_succ_pow_le hN hNq hz2 hc hr hq 2
  have h3 := abs_div_real_pow_le_b1A2 hz3 hc hr hq 3
  have h4 := abs_numerator_mul_div_succ_pow_le hN hNq hz4 hc hr hq 3
  simp only [Nat.reduceAdd, pow_one] at h2 h4
  let a := -lambdaD1 y * lambdaD2 x / q ^ 2
  let b := 2 * N * lambdaD2 x * lambdaD1 y / q ^ 3
  let d := 2 * lambdaD1 y * lambdaD1 x ^ 2 / q ^ 3
  let e := 6 * N * lambdaD1 x ^ 2 * lambdaD1 y / q ^ 4
  have h2' : |b| ≤ (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 := by
    dsimp [b]
    convert h2 using 1 <;> ring
  have h4' : |e| ≤ (6 * (2 * r) ^ 2 * (2 * r)) / (c * r ^ 2) ^ 3 := by
    dsimp [e]
    convert h4 using 1 <;> ring
  change |a + b + d - e| ≤ (12 * c⁻¹ ^ 2 + 64 * c⁻¹ ^ 3) / r ^ 3
  have htri : |a + b + d - e| ≤ |a| + |b| + |d| + |e| := by
    have h := abs_sub (a + b + d) e
    have h3t := abs_add_le (a + b) d
    have h2t := abs_add_le a b
    linarith
  calc
    _ ≤ |a| + |b| + |d| + |e| := htri
    _ ≤ ((2 * r) * 2) / (c * r ^ 2) ^ 2 + (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (6 * (2 * r) ^ 2 * (2 * r)) / (c * r ^ 2) ^ 3 := by
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · dsimp [a]; simpa only [neg_mul, neg_div, abs_neg] using h1
          · exact h2'
        · exact h3
      · exact h4'
    _ = (12 * c⁻¹ ^ 2 + 64 * c⁻¹ ^ 3) / r ^ 3 := by
      field_simp [hc.ne', hr.ne'] <;> ring

/-- Uniform mixed `(1,2)` bound for `K`. -/
theorem abs_transverseMassQuotientXY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    |transverseMassQuotientXY2 μ x y| ≤
      (12 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 80 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  let N := transverseMassNumerator μ y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by dsimp [q, c, r]; unfold massiveDenominator; linarith
  have hN : 0 ≤ N := (transverseMassNumerator_pos hμ y).le
  have hNq : N ≤ q := transverseMassNumerator_le_denominator μ x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy : |lambdaD1 y| ≤ 2 * r := by
    have h := abs_lambdaD1_le_radius y x
    rwa [frequencyRadius_comm] at h
  have hp1 : |lambdaD2 y * lambdaD1 x| ≤ 2 * (2 * r) :=
    abs_mul_le_mul_b1A2 (abs_lambdaD2_le y) hLx (by norm_num)
  have hp2 : |lambdaD1 y * lambdaD1 x * lambdaD1 y| ≤ (2 * r) * (2 * r) * (2 * r) := by
    exact abs_mul_le_mul_b1A2
      (abs_mul_le_mul_b1A2 hLy hLx (by positivity)) hLy (by positivity)
  have hp3 : |lambdaD1 x * lambdaD2 y| ≤ (2 * r) * 2 :=
    abs_mul_le_mul_b1A2 hLx (abs_lambdaD2_le y) (by positivity)
  have hp4 : |lambdaD1 x * lambdaD1 y ^ 2| ≤ (2 * r) * (2 * r) ^ 2 := by
    apply abs_mul_le_mul_b1A2 hLx _ (by positivity)
    have h := abs_lambdaD1_pow_le y x 2
    rwa [frequencyRadius_comm] at h
  have hz2 : |4 * lambdaD1 y * lambdaD1 x * lambdaD1 y| ≤
      4 * (2 * r) * (2 * r) * (2 * r) := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 4) hp2
  have hz3 : |2 * lambdaD1 x * lambdaD2 y| ≤ 2 * (2 * r) * 2 := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 2) hp3
  have hz4 : |6 * lambdaD1 x * lambdaD1 y ^ 2| ≤ 6 * (2 * r) * (2 * r) ^ 2 := by
    simpa only [mul_assoc] using abs_const_mul_le (by norm_num : (0 : ℝ) ≤ 6) hp4
  have h1 := abs_div_real_pow_le_b1A2 hp1 hc hr hq 2
  have h2 := abs_div_real_pow_le_b1A2 hz2 hc hr hq 3
  have h3 := abs_numerator_mul_div_succ_pow_le hN hNq hz3 hc hr hq 2
  have h4 := abs_numerator_mul_div_succ_pow_le hN hNq hz4 hc hr hq 3
  simp only [Nat.reduceAdd, pow_one] at h3 h4
  let a := -lambdaD2 y * lambdaD1 x / q ^ 2
  let b := 4 * lambdaD1 y * lambdaD1 x * lambdaD1 y / q ^ 3
  let d := 2 * N * lambdaD1 x * lambdaD2 y / q ^ 3
  let e := 6 * N * lambdaD1 x * lambdaD1 y ^ 2 / q ^ 4
  have h3' : |d| ≤ (2 * (2 * r) * 2) / (c * r ^ 2) ^ 2 := by
    dsimp [d]
    convert h3 using 1 <;> ring
  have h4' : |e| ≤ (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 := by
    dsimp [e]
    convert h4 using 1 <;> ring
  change |a + b + d - e| ≤ (12 * c⁻¹ ^ 2 + 80 * c⁻¹ ^ 3) / r ^ 3
  have htri : |a + b + d - e| ≤ |a| + |b| + |d| + |e| := by
    have h := abs_sub (a + b + d) e
    have h3t := abs_add_le (a + b) d
    have h2t := abs_add_le a b
    linarith
  calc
    _ ≤ |a| + |b| + |d| + |e| := htri
    _ ≤ (2 * (2 * r)) / (c * r ^ 2) ^ 2 + (4 * (2 * r) * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 +
        (2 * (2 * r) * 2) / (c * r ^ 2) ^ 2 + (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 := by
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · dsimp [a]; simpa only [neg_mul, neg_div, abs_neg] using h1
          · exact h2
        · exact h3'
      · exact h4'
    _ = (12 * c⁻¹ ^ 2 + 80 * c⁻¹ ^ 3) / r ^ 3 := by
      field_simp [hc.ne', hr.ne'] <;> ring


/-- Uniform Mikhlin constants for the four off-diagonal first-family members. -/
def firstFamilyB1A2C0 : ℝ := 2
def firstFamilyB1A2C1 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) + 8 * (4 / Real.pi ^ 2)⁻¹
def firstFamilyB1A2C2 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) ^ 2 +
    (10 * (Real.sqrt 2 * Real.pi) + 8) * (4 / Real.pi ^ 2)⁻¹ +
    32 * (4 / Real.pi ^ 2)⁻¹ ^ 2
def firstFamilyB1A2C3 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) ^ 3 +
    (12 * (Real.sqrt 2 * Real.pi) ^ 2 + 32 * (Real.sqrt 2 * Real.pi)) *
      (4 / Real.pi ^ 2)⁻¹ +
    (96 * (Real.sqrt 2 * Real.pi) + 96) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
    192 * (4 / Real.pi ^ 2)⁻¹ ^ 3

private lemma norm_mul_real_neg_b1A2 (P : ℂ) (z : ℝ) :
    ‖P * (-z : ℂ)‖ = ‖P‖ * |z| := by
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_one_sub_K_b1A2 (μ x y : ℝ) :
    ‖((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ =
      |1 - transverseMassQuotient μ x y| := by
  calc
    ‖((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ =
        ‖(1 - transverseMassQuotient μ x y : ℝ)‖ := Complex.norm_real _
    _ = _ := Real.norm_eq_abs _

private lemma radius_pos_b1A2 {x y : ℝ} (hxy : (x, y) ≠ 0) :
    0 < frequencyRadius x y := frequencyRadius_pos hxy

/-- A common denominator conversion for the one-dimensional fundamental-square bounds. -/
private lemma two_le_radius_mul_inv_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A ≤ A * R / r := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have h1 : 1 ≤ R / r := (le_div_iff₀ hr).2 (by simpa using hrR)
  calc
    A = A * 1 := (mul_one A).symm
    _ ≤ A * (R / r) := mul_le_mul_of_nonneg_left h1 hA
    _ = A * R / r := by ring

private lemma two_le_radius_sq_mul_inv_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A ≤ A * R ^ 2 / r ^ 2 := by
  have hs : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR : 0 ≤ R := hr.le.trans hrR
  have hsR : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have h1 : 1 ≤ R ^ 2 / r ^ 2 := (le_div_iff₀ hs).2 (by simpa using hsR)
  calc
    A = A * 1 := (mul_one A).symm
    _ ≤ A * (R ^ 2 / r ^ 2) := mul_le_mul_of_nonneg_left h1 hA
    _ = A * R ^ 2 / r ^ 2 := by ring

private lemma two_le_radius_cube_mul_inv_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A ≤ A * R ^ 3 / r ^ 3 := by
  have hs : 0 < r ^ 3 := by positivity
  have hR : 0 ≤ R := hr.le.trans hrR
  have hsR : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr.le hrR 3
  have h1 : 1 ≤ R ^ 3 / r ^ 3 := (le_div_iff₀ hs).2 (by simpa using hsR)
  calc
    A = A * 1 := (mul_one A).symm
    _ ≤ A * (R ^ 3 / r ^ 3) := mul_le_mul_of_nonneg_left h1 hA
    _ = A * R ^ 3 / r ^ 3 := by ring

private lemma inv_radius_mono_b1A2 {r R A B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) (hAB : A ≤ B) :
    A / r ≤ B * R / r ^ 2 := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have hBs : 0 ≤ B * R := mul_nonneg (hA.trans hAB) hR
  have hstep : A ≤ B * R / r := by
    calc
      A ≤ B := hAB
      _ ≤ B * R / r := two_le_radius_mul_inv_b1A2 hr hrR (hA.trans hAB)
  exact (div_le_div_of_nonneg_right hstep hr.le).trans_eq (by field_simp [hr.ne'] <;> ring)

private lemma inv_radius_sq_mono_b1A2 {r R A B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) (hAB : A ≤ B) :
    A / r ≤ B * R ^ 2 / r ^ 3 := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have hstep : A ≤ B * R ^ 2 / r ^ 2 := by
    calc
      A ≤ B := hAB
      _ ≤ B * R ^ 2 / r ^ 2 := two_le_radius_sq_mul_inv_b1A2 hr hrR (hA.trans hAB)
  exact (div_le_div_of_nonneg_right hstep hr.le).trans_eq (by field_simp [hr.ne'] <;> ring)

private lemma inv_radius_sq_to_cube_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A / r ^ 2 ≤ A * R / r ^ 3 := by
  simpa only [one_mul] using
    div_square_le_div_cube_mul_b1A2 (c := 1) hA zero_lt_one hr hrR

/-- First pure `x` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D1X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D1X μ x y‖ ≤ firstFamilyB1A2C1 / frequencyRadius x y := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hK := abs_transverseMassQuotientX_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hK
  change ‖firstFamilyB1A2FactorD1X μ x y‖ ≤ firstFamilyB1A2C1 / r
  unfold firstFamilyB1A2FactorD1X
  rw [add_comm]
  calc
    _ ≤ ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyX x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = ‖firstFamilyB1A2Poly x y‖ * |transverseMassQuotientX μ x y| +
        ‖firstFamilyB1A2PolyX x y‖ * |1 - transverseMassQuotient μ x y| := by
      rw [norm_mul_real_neg_b1A2, norm_mul, norm_one_sub_K_b1A2]
    _ ≤ 2 * ((2 * c⁻¹) / r) + 2 * 1 := by
      apply add_le_add
      · exact mul_le_mul (norm_firstFamilyB1A2Poly_le x y) hK (abs_nonneg _) (by norm_num)
      · exact mul_le_mul (norm_firstFamilyB1A2PolyX_le x y)
          (abs_one_sub_transverseMassQuotient_le_one hμ x y) (abs_nonneg _) (by norm_num)
    _ ≤ (2 * R + 8 * c⁻¹) / r := by
      have hbase : 2 ≤ 2 * R / r := two_le_radius_mul_inv_b1A2 (A := 2) hr hrR (by norm_num)
      field_simp [hr.ne'] at hbase ⊢
      nlinarith [show 0 ≤ c⁻¹ from le_of_lt (inv_pos.mpr hc)]
    _ = firstFamilyB1A2C1 / r := by rfl

/-- First pure `y` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D1Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D1Y μ x y‖ ≤ firstFamilyB1A2C1 / frequencyRadius x y := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hK := abs_transverseMassQuotientY_le hμ hx hy hxy
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hK
  change ‖firstFamilyB1A2FactorD1Y μ x y‖ ≤ firstFamilyB1A2C1 / r
  unfold firstFamilyB1A2FactorD1Y
  rw [add_comm]
  calc
    _ ≤ ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyY x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = ‖firstFamilyB1A2Poly x y‖ * |transverseMassQuotientY μ x y| +
        ‖firstFamilyB1A2PolyY x y‖ * |1 - transverseMassQuotient μ x y| := by
      rw [norm_mul_real_neg_b1A2, norm_mul, norm_one_sub_K_b1A2]
    _ ≤ 2 * ((4 * c⁻¹) / r) + 1 * 1 := by
      apply add_le_add
      · exact mul_le_mul (norm_firstFamilyB1A2Poly_le x y) hK (abs_nonneg _) (by norm_num)
      · rw [norm_firstFamilyB1A2PolyY, one_mul]
        simpa only [one_mul] using abs_one_sub_transverseMassQuotient_le_one hμ x y
    _ ≤ (2 * R + 8 * c⁻¹) / r := by
      have hbase : 1 ≤ R / r := by
        simpa only [one_mul] using two_le_radius_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      field_simp [hr.ne'] at hbase ⊢
      nlinarith [show 0 ≤ c⁻¹ from le_of_lt (inv_pos.mpr hc), hR]
    _ = firstFamilyB1A2C1 / r := by rfl


private lemma norm_poly_H_le_b1A2 {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    {P : ℂ} {B : ℝ} (hP : ‖P‖ ≤ B) :
    ‖P * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ ≤ B := by
  rw [norm_mul, norm_one_sub_K_b1A2]
  calc
    ‖P‖ * |1 - transverseMassQuotient μ x y| ≤ B * 1 :=
      mul_le_mul hP (abs_one_sub_transverseMassQuotient_le_one hμ x y)
        (abs_nonneg _) ((norm_nonneg _).trans hP)
    _ = B := mul_one _

private lemma norm_poly_neg_le_b1A2 {P : ℂ} {z : ℝ} {B A : ℝ}
    (hP : ‖P‖ ≤ B) (hz : |z| ≤ A) :
    ‖P * (-z : ℂ)‖ ≤ B * A := by
  rw [norm_mul_real_neg_b1A2]
  exact mul_le_mul hP hz (abs_nonneg _) ((norm_nonneg _).trans hP)

private lemma norm_two_poly_neg_le_b1A2 {P : ℂ} {z : ℝ} {B A : ℝ}
    (hP : ‖P‖ ≤ B) (hz : |z| ≤ A) :
    ‖(2 : ℂ) * P * (-z : ℂ)‖ ≤ 2 * (B * A) := by
  calc
    ‖(2 : ℂ) * P * (-z : ℂ)‖ = 2 * ‖P * (-z : ℂ)‖ := by simp [norm_mul, mul_assoc]
    _ ≤ 2 * (B * A) := mul_le_mul_of_nonneg_left (norm_poly_neg_le_b1A2 hP hz) (by norm_num)

private lemma norm_three_poly_neg_le_b1A2 {P : ℂ} {z : ℝ} {B A : ℝ}
    (hP : ‖P‖ ≤ B) (hz : |z| ≤ A) :
    ‖(3 : ℂ) * P * (-z : ℂ)‖ ≤ 3 * (B * A) := by
  calc
    ‖(3 : ℂ) * P * (-z : ℂ)‖ = 3 * ‖P * (-z : ℂ)‖ := by simp [norm_mul, mul_assoc]
    _ ≤ 3 * (B * A) := mul_le_mul_of_nonneg_left (norm_poly_neg_le_b1A2 hP hz) (by norm_num)

private lemma norm_sum4_le_b1A2 (a b d e : ℂ) :
    ‖a + b + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_add_le (a + b + d) e, norm_add_le (a + b) d, norm_add_le a b]

private lemma norm_sum6_le_b1A2 (a b d e f g : ℂ) :
    ‖a + b + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  linarith [norm_add_le (a + b + d + e + f) g, norm_add_le (a + b + d + e) f,
    norm_add_le (a + b + d) e, norm_add_le (a + b) d, norm_add_le a b]

private lemma inv_radius_to_sq_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A / r ≤ A * R / r ^ 2 := by
  have h := div_le_div_of_nonneg_right (two_le_radius_mul_inv_b1A2 hr hrR hA) hr.le
  exact h.trans_eq (by field_simp [hr.ne'] <;> ring)

private lemma inv_radius_to_cube_b1A2 {r R A : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : 0 ≤ A) :
    A / r ≤ A * R ^ 2 / r ^ 3 := by
  have h := div_le_div_of_nonneg_right (two_le_radius_sq_mul_inv_b1A2 hr hrR hA) hr.le
  exact h.trans_eq (by field_simp [hr.ne'] <;> ring)

private lemma norm_sum3_le_b1A2 (a b d : ℂ) :
    ‖a + b + d‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ := by
  linarith [norm_add_le (a + b) d, norm_add_le a b]

/-- Second pure `x` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D2X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D2X μ x y‖ ≤ firstFamilyB1A2C2 / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hK1 := abs_transverseMassQuotientX_le hμ hx hy hxy
  have hK2 := abs_transverseMassQuotientX2_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hK1
  change |transverseMassQuotientX2 μ x y| ≤ (2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2 at hK2
  change ‖firstFamilyB1A2FactorD2X μ x y‖ ≤ firstFamilyB1A2C2 / r ^ 2
  unfold firstFamilyB1A2FactorD2X
  calc
    _ ≤ ‖firstFamilyB1A2PolyX2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ)‖ :=
      norm_sum3_le_b1A2 _ _ _
    _ ≤ 2 + 2 * (2 * ((2 * c⁻¹) / r)) +
        2 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2) :=
      add_le_add
        (add_le_add (norm_poly_H_le_b1A2 hμ (norm_firstFamilyB1A2PolyX2_le x y))
          (norm_two_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX_le x y) hK1))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hK2)
    _ ≤ (2 * R ^ 2) / r ^ 2 + ((8 * c⁻¹) * R) / r ^ 2 +
        2 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2) := by
      have h0 := two_le_radius_sq_mul_inv_b1A2 (A := 2) hr hrR (by norm_num)
      have h1 := inv_radius_to_sq_b1A2 (A := 8 * c⁻¹) hr hrR (by positivity)
      have h1' : 2 * (2 * (2 * c⁻¹ / r)) ≤ (8 * c⁻¹ * R) / r ^ 2 := by
        convert h1 using 1 <;> ring
      exact add_le_add (add_le_add h0 h1') (le_refl _)
    _ = (2 * R ^ 2 + (8 * R + 4) * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2 := by ring
    _ ≤ firstFamilyB1A2C2 / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      unfold firstFamilyB1A2C2
      dsimp [c, R]
      have hp : 0 ≤ 4 / Real.pi ^ 2 := by positivity
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := inv_nonneg.mpr hp
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      nlinarith [mul_nonneg (show 0 ≤ 2 * (Real.sqrt 2 * Real.pi) + 4 by positivity) hi,
        sq_nonneg (4 / Real.pi ^ 2)⁻¹]

/-- Second pure `y` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D2Y μ x y‖ ≤ firstFamilyB1A2C2 / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hK1 := abs_transverseMassQuotientY_le hμ hx hy hxy
  have hK2 := abs_transverseMassQuotientY2_le hμ hx hy hxy
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hK1
  change |transverseMassQuotientY2 μ x y| ≤ (4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2 at hK2
  change ‖firstFamilyB1A2FactorD2Y μ x y‖ ≤ firstFamilyB1A2C2 / r ^ 2
  unfold firstFamilyB1A2FactorD2Y
  calc
    _ ≤ ‖firstFamilyB1A2PolyY2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ)‖ :=
      norm_sum3_le_b1A2 _ _ _
    _ ≤ 1 + 2 * (1 * ((4 * c⁻¹) / r)) +
        2 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2) :=
      add_le_add
        (add_le_add (norm_poly_H_le_b1A2 hμ (by simp only [norm_firstFamilyB1A2PolyY2]; exact le_rfl))
          (norm_two_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY]; exact le_rfl) hK1))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hK2)
    _ ≤ R ^ 2 / r ^ 2 + ((8 * c⁻¹) * R) / r ^ 2 +
        2 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2) := by
      have h0 : 1 ≤ R ^ 2 / r ^ 2 := by
        simpa only [one_mul] using two_le_radius_sq_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      have h1 := inv_radius_to_sq_b1A2 (A := 8 * c⁻¹) hr hrR (by positivity)
      have h1' : 2 * (1 * (4 * c⁻¹ / r)) ≤ (8 * c⁻¹ * R) / r ^ 2 := by
        convert h1 using 1 <;> ring
      exact add_le_add (add_le_add h0 h1') (le_refl _)
    _ = (R ^ 2 + (8 * R + 8) * c⁻¹ + 32 * c⁻¹ ^ 2) / r ^ 2 := by ring
    _ ≤ firstFamilyB1A2C2 / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      unfold firstFamilyB1A2C2
      dsimp [c, R]
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      nlinarith [sq_nonneg (Real.sqrt 2 * Real.pi), mul_nonneg hR' hi]

/-- Mixed `(1,1)` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2XY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2XY μ x y‖ ≤ firstFamilyB1A2C2 / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hKx := abs_transverseMassQuotientX_le hμ hx hy hxy
  have hKy := abs_transverseMassQuotientY_le hμ hx hy hxy
  have hKxy := abs_transverseMassQuotientXY_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hKx
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hKy
  change |transverseMassQuotientXY μ x y| ≤ (12 * c⁻¹ ^ 2) / r ^ 2 at hKxy
  change ‖firstFamilyB1A2FactorXY μ x y‖ ≤ firstFamilyB1A2C2 / r ^ 2
  unfold firstFamilyB1A2FactorXY
  calc
    _ ≤ ‖firstFamilyB1A2PolyXY x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyY x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyX x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ)‖ :=
      norm_sum4_le_b1A2 _ _ _ _
    _ ≤ 1 + 1 * ((2 * c⁻¹) / r) + 2 * ((4 * c⁻¹) / r) +
        2 * ((12 * c⁻¹ ^ 2) / r ^ 2) := by
      exact add_le_add (add_le_add (add_le_add
        (norm_poly_H_le_b1A2 hμ (by simp only [norm_firstFamilyB1A2PolyXY]; exact le_rfl))
        (norm_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY]; exact le_rfl) hKx))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX_le x y) hKy))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hKxy)
    _ ≤ R ^ 2 / r ^ 2 + ((2 * c⁻¹) * R) / r ^ 2 + ((8 * c⁻¹) * R) / r ^ 2 +
        2 * ((12 * c⁻¹ ^ 2) / r ^ 2) := by
      have h0 : 1 ≤ R ^ 2 / r ^ 2 := by
        simpa only [one_mul] using two_le_radius_sq_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      have h1 := inv_radius_to_sq_b1A2 (A := 2 * c⁻¹) hr hrR (by positivity)
      have h2 := inv_radius_to_sq_b1A2 (A := 8 * c⁻¹) hr hrR (by positivity)
      have h1' : 1 * (2 * c⁻¹ / r) ≤ (2 * c⁻¹ * R) / r ^ 2 := by
        convert h1 using 1 <;> ring
      have h2' : 2 * (4 * c⁻¹ / r) ≤ (8 * c⁻¹ * R) / r ^ 2 := by
        convert h2 using 1 <;> ring
      exact add_le_add (add_le_add (add_le_add h0 h1') h2') (le_refl _)
    _ = (R ^ 2 + 10 * R * c⁻¹ + 24 * c⁻¹ ^ 2) / r ^ 2 := by ring
    _ ≤ firstFamilyB1A2C2 / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      unfold firstFamilyB1A2C2
      dsimp [c, R]
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      nlinarith [sq_nonneg (Real.sqrt 2 * Real.pi), mul_nonneg hR' hi,
        sq_nonneg (4 / Real.pi ^ 2)⁻¹]


set_option maxHeartbeats 800000 in
/-- Third pure `x` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D3X_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D3X μ x y‖ ≤ firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hK1 := abs_transverseMassQuotientX_le hμ hx hy hxy
  have hK2 := abs_transverseMassQuotientX2_le hμ hx hy hxy
  have hK3 := abs_transverseMassQuotientX3_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hK1
  change |transverseMassQuotientX2 μ x y| ≤ (2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2 at hK2
  change |transverseMassQuotientX3 μ x y| ≤
    (2 * R * c⁻¹ + 24 * c⁻¹ ^ 2 + 48 * c⁻¹ ^ 3) / r ^ 3 at hK3
  change ‖firstFamilyB1A2FactorD3X μ x y‖ ≤ firstFamilyB1A2C3 / r ^ 3
  unfold firstFamilyB1A2FactorD3X
  calc
    _ ≤ ‖firstFamilyB1A2PolyX3 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖3 * firstFamilyB1A2PolyX2 x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖3 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientX3 μ x y : ℝ) : ℂ)‖ :=
      norm_sum4_le_b1A2 _ _ _ _
    _ ≤ 2 + 3 * (2 * ((2 * c⁻¹) / r)) + 3 * (2 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2)) +
        2 * ((2 * R * c⁻¹ + 24 * c⁻¹ ^ 2 + 48 * c⁻¹ ^ 3) / r ^ 3) := by
      exact add_le_add (add_le_add (add_le_add
        (norm_poly_H_le_b1A2 hμ (norm_firstFamilyB1A2PolyX3_le x y))
        (norm_three_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX2_le x y) hK1))
        (norm_three_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX_le x y) hK2))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hK3)
    _ ≤ (2 * R ^ 3) / r ^ 3 + ((12 * c⁻¹) * R ^ 2) / r ^ 3 +
        ((12 * c⁻¹) * R) / r ^ 3 + ((48 * c⁻¹ ^ 2) * R) / r ^ 3 +
        2 * ((2 * R * c⁻¹ + 24 * c⁻¹ ^ 2 + 48 * c⁻¹ ^ 3) / r ^ 3) := by
      have h0 := two_le_radius_cube_mul_inv_b1A2 (A := 2) hr hrR (by norm_num)
      have h1 := inv_radius_to_cube_b1A2 (A := 12 * c⁻¹) hr hrR (by positivity)
      have h2 := inv_radius_sq_to_cube_b1A2 (A := 12 * c⁻¹) hr hrR (by positivity)
      have h3 := inv_radius_sq_to_cube_b1A2 (A := 48 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h1' : 3 * (2 * (2 * c⁻¹ / r)) ≤ (12 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h1 using 1 <;> ring
      have h2' : 3 * (2 * (2 * c⁻¹ / r ^ 2)) ≤ (12 * c⁻¹ * R) / r ^ 3 := by
        convert h2 using 1 <;> ring
      have h3' : 3 * (2 * (8 * c⁻¹ ^ 2 / r ^ 2)) ≤ (48 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        convert h3 using 1 <;> ring
      have h01 := add_le_add h0 h1'
      have h23 : 3 * (2 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2)) ≤
          (12 * c⁻¹ * R) / r ^ 3 + (48 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        calc
          _ = 3 * (2 * (2 * c⁻¹ / r ^ 2)) +
              3 * (2 * (8 * c⁻¹ ^ 2 / r ^ 2)) := by ring
          _ ≤ _ := add_le_add h2' h3'
      simpa only [add_assoc] using add_le_add (add_le_add h01 h23) (le_refl _)
    _ = (2 * R ^ 3 + (12 * R ^ 2 + 16 * R) * c⁻¹ +
        (48 * R + 48) * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3 := by ring
    _ ≤ firstFamilyB1A2C3 / r ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ r ^ 3)
      unfold firstFamilyB1A2C3
      dsimp [c, R]
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      nlinarith [mul_nonneg hR' hi, sq_nonneg (4 / Real.pi ^ 2)⁻¹,
        sq_nonneg (Real.sqrt 2 * Real.pi)]

set_option maxHeartbeats 800000 in
/-- Third pure `y` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2D3Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2D3Y μ x y‖ ≤ firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hK1 := abs_transverseMassQuotientY_le hμ hx hy hxy
  have hK2 := abs_transverseMassQuotientY2_le hμ hx hy hxy
  have hK3 := abs_transverseMassQuotientY3_le hμ hx hy hxy
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hK1
  change |transverseMassQuotientY2 μ x y| ≤ (4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2 at hK2
  change |transverseMassQuotientY3 μ x y| ≤
    (4 * R * c⁻¹ + 48 * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3 at hK3
  change ‖firstFamilyB1A2FactorD3Y μ x y‖ ≤ firstFamilyB1A2C3 / r ^ 3
  unfold firstFamilyB1A2FactorD3Y
  calc
    _ ≤ ‖firstFamilyB1A2PolyY3 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖3 * firstFamilyB1A2PolyY2 x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖3 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientY3 μ x y : ℝ) : ℂ)‖ :=
      norm_sum4_le_b1A2 _ _ _ _
    _ ≤ 1 + 3 * (1 * ((4 * c⁻¹) / r)) + 3 * (1 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2)) +
        2 * ((4 * R * c⁻¹ + 48 * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3) := by
      exact add_le_add (add_le_add (add_le_add
        (norm_poly_H_le_b1A2 hμ (by simp only [norm_firstFamilyB1A2PolyY3]; exact le_rfl))
        (norm_three_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY2]; exact le_rfl) hK1))
        (norm_three_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY]; exact le_rfl) hK2))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hK3)
    _ ≤ R ^ 3 / r ^ 3 + ((12 * c⁻¹) * R ^ 2) / r ^ 3 +
        ((12 * c⁻¹) * R) / r ^ 3 + ((48 * c⁻¹ ^ 2) * R) / r ^ 3 +
        2 * ((4 * R * c⁻¹ + 48 * c⁻¹ ^ 2 + 96 * c⁻¹ ^ 3) / r ^ 3) := by
      have h0 : 1 ≤ R ^ 3 / r ^ 3 := by
        simpa only [one_mul] using two_le_radius_cube_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      have h1 := inv_radius_to_cube_b1A2 (A := 12 * c⁻¹) hr hrR (by positivity)
      have h2 := inv_radius_sq_to_cube_b1A2 (A := 12 * c⁻¹) hr hrR (by positivity)
      have h3 := inv_radius_sq_to_cube_b1A2 (A := 48 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h1' : 3 * (1 * (4 * c⁻¹ / r)) ≤ (12 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h1 using 1 <;> ring
      have h2' : 3 * (1 * (4 * c⁻¹ / r ^ 2)) ≤ (12 * c⁻¹ * R) / r ^ 3 := by
        convert h2 using 1 <;> ring
      have h3' : 3 * (1 * (16 * c⁻¹ ^ 2 / r ^ 2)) ≤ (48 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        convert h3 using 1 <;> ring
      have h01 := add_le_add h0 h1'
      have h23 : 3 * (1 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2)) ≤
          (12 * c⁻¹ * R) / r ^ 3 + (48 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        calc
          _ = 3 * (1 * (4 * c⁻¹ / r ^ 2)) +
              3 * (1 * (16 * c⁻¹ ^ 2 / r ^ 2)) := by ring
          _ ≤ _ := add_le_add h2' h3'
      simpa only [add_assoc] using add_le_add (add_le_add h01 h23) (le_refl _)
    _ = (R ^ 3 + (12 * R ^ 2 + 20 * R) * c⁻¹ +
        (48 * R + 96) * c⁻¹ ^ 2 + 192 * c⁻¹ ^ 3) / r ^ 3 := by ring
    _ ≤ firstFamilyB1A2C3 / r ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ r ^ 3)
      unfold firstFamilyB1A2C3
      dsimp [c, R]
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      nlinarith [mul_nonneg hR' hi, sq_nonneg (4 / Real.pi ^ 2)⁻¹,
        pow_nonneg hR' 3]

set_option maxHeartbeats 800000 in
/-- Mixed `(2,1)` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2X2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2X2Y μ x y‖ ≤ firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hKx := abs_transverseMassQuotientX_le hμ hx hy hxy
  have hKx2 := abs_transverseMassQuotientX2_le hμ hx hy hxy
  have hKy := abs_transverseMassQuotientY_le hμ hx hy hxy
  have hKxy := abs_transverseMassQuotientXY_le hμ hx hy hxy
  have hKx2y := abs_transverseMassQuotientX2Y_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hKx
  change |transverseMassQuotientX2 μ x y| ≤
    (2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2 at hKx2
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hKy
  change |transverseMassQuotientXY μ x y| ≤ (12 * c⁻¹ ^ 2) / r ^ 2 at hKxy
  change |transverseMassQuotientX2Y μ x y| ≤
    (12 * c⁻¹ ^ 2 + 64 * c⁻¹ ^ 3) / r ^ 3 at hKx2y
  change ‖firstFamilyB1A2FactorX2Y μ x y‖ ≤ firstFamilyB1A2C3 / r ^ 3
  unfold firstFamilyB1A2FactorX2Y
  calc
    _ ≤ ‖firstFamilyB1A2PolyX2Y x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyXY x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyY x y * (-(transverseMassQuotientX2 μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyX2 x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyX x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientX2Y μ x y : ℝ) : ℂ)‖ :=
      norm_sum6_le_b1A2 _ _ _ _ _ _
    _ ≤ 1 + 2 * (1 * ((2 * c⁻¹) / r)) +
        1 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2) + 2 * ((4 * c⁻¹) / r) +
        2 * (2 * ((12 * c⁻¹ ^ 2) / r ^ 2)) +
        2 * ((12 * c⁻¹ ^ 2 + 64 * c⁻¹ ^ 3) / r ^ 3) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (norm_poly_H_le_b1A2 hμ (by simp only [norm_firstFamilyB1A2PolyX2Y]; exact le_rfl))
        (norm_two_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyXY]; exact le_rfl) hKx))
        (norm_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY]; exact le_rfl) hKx2))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX2_le x y) hKy))
        (norm_two_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX_le x y) hKxy))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hKx2y)
    _ ≤ R ^ 3 / r ^ 3 + ((4 * c⁻¹) * R ^ 2) / r ^ 3 +
        ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) * R) / r ^ 3 + ((8 * c⁻¹) * R ^ 2) / r ^ 3 +
        ((48 * c⁻¹ ^ 2) * R) / r ^ 3 +
        2 * ((12 * c⁻¹ ^ 2 + 64 * c⁻¹ ^ 3) / r ^ 3) := by
      have h0 : 1 ≤ R ^ 3 / r ^ 3 := by
        simpa only [one_mul] using two_le_radius_cube_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      have h1 := inv_radius_to_cube_b1A2 (A := 4 * c⁻¹) hr hrR (by positivity)
      have h2 := inv_radius_sq_to_cube_b1A2 (A := 2 * c⁻¹ + 8 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h3 := inv_radius_to_cube_b1A2 (A := 8 * c⁻¹) hr hrR (by positivity)
      have h4 := inv_radius_sq_to_cube_b1A2 (A := 48 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h1' : 2 * (1 * (2 * c⁻¹ / r)) ≤ (4 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h1 using 1 <;> ring
      have h2' : 1 * ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) / r ^ 2) ≤
          ((2 * c⁻¹ + 8 * c⁻¹ ^ 2) * R) / r ^ 3 := by
        simpa only [one_mul] using h2
      have h3' : 2 * (4 * c⁻¹ / r) ≤ (8 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h3 using 1 <;> ring
      have h4' : 2 * (2 * (12 * c⁻¹ ^ 2 / r ^ 2)) ≤ (48 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        convert h4 using 1 <;> ring
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0 h1') h2') h3') h4')
        (le_refl _)
    _ = (R ^ 3 + (12 * R ^ 2 + 2 * R) * c⁻¹ +
        (56 * R + 24) * c⁻¹ ^ 2 + 128 * c⁻¹ ^ 3) / r ^ 3 := by ring
    _ ≤ firstFamilyB1A2C3 / r ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ r ^ 3)
      unfold firstFamilyB1A2C3
      dsimp [c, R]
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      nlinarith [pow_nonneg hR' 3, mul_nonneg hR' hi,
        mul_nonneg hR' (sq_nonneg (4 / Real.pi ^ 2)⁻¹),
        sq_nonneg (4 / Real.pi ^ 2)⁻¹, pow_nonneg hi 3]

set_option maxHeartbeats 800000 in
/-- Mixed `(1,2)` Mikhlin bound for the literal `b₁ A₂` symbol. -/
theorem norm_firstFamilyB1A2XY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstFamilyB1A2XY2 μ x y‖ ≤ firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  have hr : 0 < r := frequencyRadius_pos hxy
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  have hKx := abs_transverseMassQuotientX_le hμ hx hy hxy
  have hKy := abs_transverseMassQuotientY_le hμ hx hy hxy
  have hKy2 := abs_transverseMassQuotientY2_le hμ hx hy hxy
  have hKxy := abs_transverseMassQuotientXY_le hμ hx hy hxy
  have hKxy2 := abs_transverseMassQuotientXY2_le hμ hx hy hxy
  change |transverseMassQuotientX μ x y| ≤ (2 * c⁻¹) / r at hKx
  change |transverseMassQuotientY μ x y| ≤ (4 * c⁻¹) / r at hKy
  change |transverseMassQuotientY2 μ x y| ≤
    (4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2 at hKy2
  change |transverseMassQuotientXY μ x y| ≤ (12 * c⁻¹ ^ 2) / r ^ 2 at hKxy
  change |transverseMassQuotientXY2 μ x y| ≤
    (12 * c⁻¹ ^ 2 + 80 * c⁻¹ ^ 3) / r ^ 3 at hKxy2
  change ‖firstFamilyB1A2FactorXY2 μ x y‖ ≤ firstFamilyB1A2C3 / r ^ 3
  unfold firstFamilyB1A2FactorXY2
  calc
    _ ≤ ‖firstFamilyB1A2PolyXY2 x y * ((1 - transverseMassQuotient μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyY2 x y * (-(transverseMassQuotientX μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyXY x y * (-(transverseMassQuotientY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2PolyX x y * (-(transverseMassQuotientY2 μ x y : ℝ) : ℂ)‖ +
        ‖2 * firstFamilyB1A2PolyY x y * (-(transverseMassQuotientXY μ x y : ℝ) : ℂ)‖ +
        ‖firstFamilyB1A2Poly x y * (-(transverseMassQuotientXY2 μ x y : ℝ) : ℂ)‖ :=
      norm_sum6_le_b1A2 _ _ _ _ _ _
    _ ≤ 1 + 1 * ((2 * c⁻¹) / r) + 2 * (1 * ((4 * c⁻¹) / r)) +
        2 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2) +
        2 * (1 * ((12 * c⁻¹ ^ 2) / r ^ 2)) +
        2 * ((12 * c⁻¹ ^ 2 + 80 * c⁻¹ ^ 3) / r ^ 3) := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (norm_poly_H_le_b1A2 hμ (by simp only [norm_firstFamilyB1A2PolyXY2]; exact le_rfl))
        (norm_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY2]; exact le_rfl) hKx))
        (norm_two_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyXY]; exact le_rfl) hKy))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2PolyX_le x y) hKy2))
        (norm_two_poly_neg_le_b1A2 (by simp only [norm_firstFamilyB1A2PolyY]; exact le_rfl) hKxy))
        (norm_poly_neg_le_b1A2 (norm_firstFamilyB1A2Poly_le x y) hKxy2)
    _ ≤ R ^ 3 / r ^ 3 + ((2 * c⁻¹) * R ^ 2) / r ^ 3 +
        ((8 * c⁻¹) * R ^ 2) / r ^ 3 + ((8 * c⁻¹ + 32 * c⁻¹ ^ 2) * R) / r ^ 3 +
        ((24 * c⁻¹ ^ 2) * R) / r ^ 3 +
        2 * ((12 * c⁻¹ ^ 2 + 80 * c⁻¹ ^ 3) / r ^ 3) := by
      have h0 : 1 ≤ R ^ 3 / r ^ 3 := by
        simpa only [one_mul] using two_le_radius_cube_mul_inv_b1A2 (A := 1) hr hrR (by norm_num)
      have h1 := inv_radius_to_cube_b1A2 (A := 2 * c⁻¹) hr hrR (by positivity)
      have h2 := inv_radius_to_cube_b1A2 (A := 8 * c⁻¹) hr hrR (by positivity)
      have h3 := inv_radius_sq_to_cube_b1A2 (A := 8 * c⁻¹ + 32 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h4 := inv_radius_sq_to_cube_b1A2 (A := 24 * c⁻¹ ^ 2) hr hrR (by positivity)
      have h1' : 1 * (2 * c⁻¹ / r) ≤ (2 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h1 using 1 <;> ring
      have h2' : 2 * (1 * (4 * c⁻¹ / r)) ≤ (8 * c⁻¹ * R ^ 2) / r ^ 3 := by
        convert h2 using 1 <;> ring
      have h3' : 2 * ((4 * c⁻¹ + 16 * c⁻¹ ^ 2) / r ^ 2) ≤
          ((8 * c⁻¹ + 32 * c⁻¹ ^ 2) * R) / r ^ 3 := by
        convert h3 using 1 <;> ring
      have h4' : 2 * (1 * (12 * c⁻¹ ^ 2 / r ^ 2)) ≤ (24 * c⁻¹ ^ 2 * R) / r ^ 3 := by
        convert h4 using 1 <;> ring
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h0 h1') h2') h3') h4')
        (le_refl _)
    _ = (R ^ 3 + (10 * R ^ 2 + 8 * R) * c⁻¹ +
        (56 * R + 24) * c⁻¹ ^ 2 + 160 * c⁻¹ ^ 3) / r ^ 3 := by ring
    _ ≤ firstFamilyB1A2C3 / r ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ r ^ 3)
      unfold firstFamilyB1A2C3
      dsimp [c, R]
      have hR' : 0 ≤ Real.sqrt 2 * Real.pi := by positivity
      have hi : 0 ≤ (4 / Real.pi ^ 2)⁻¹ := by positivity
      nlinarith [pow_nonneg hR' 3, mul_nonneg hR' hi,
        mul_nonneg hR' (sq_nonneg (4 / Real.pi ^ 2)⁻¹),
        sq_nonneg (4 / Real.pi ^ 2)⁻¹, pow_nonneg hi 3]

/-- Zeroth through third pure-`x` estimates for the literal symbol. -/
theorem norm_iteratedDeriv_firstFamilyB1A2_x {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB1A2 μ t y) x‖ ≤ firstFamilyB1A2C0 ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB1A2 μ t y) x‖ ≤
      firstFamilyB1A2C1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB1A2 μ t y) x‖ ≤
      firstFamilyB1A2C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB1A2 μ t y) x‖ ≤
      firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB1A2_x,
    iteratedDeriv_one_firstFamilyB1A2_x hμ,
    iteratedDeriv_two_firstFamilyB1A2_x hμ,
    iteratedDeriv_three_firstFamilyB1A2_x hμ]
  exact ⟨by simpa only [firstFamilyB1A2C0] using norm_firstFamilyB1A2_le_two hμ x y,
    norm_firstFamilyB1A2D1X_le hμ hx hy hxy,
    norm_firstFamilyB1A2D2X_le hμ hx hy hxy,
    norm_firstFamilyB1A2D3X_le hμ hx hy hxy⟩

/-- Zeroth through third pure-`y` estimates for the literal symbol. -/
theorem norm_iteratedDeriv_firstFamilyB1A2_y {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstFamilyB1A2 μ x t) y‖ ≤ firstFamilyB1A2C0 ∧
    ‖iteratedDeriv 1 (fun t => firstFamilyB1A2 μ x t) y‖ ≤
      firstFamilyB1A2C1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstFamilyB1A2 μ x t) y‖ ≤
      firstFamilyB1A2C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstFamilyB1A2 μ x t) y‖ ≤
      firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstFamilyB1A2_y,
    iteratedDeriv_one_firstFamilyB1A2_y hμ,
    iteratedDeriv_two_firstFamilyB1A2_y hμ,
    iteratedDeriv_three_firstFamilyB1A2_y hμ]
  exact ⟨by simpa only [firstFamilyB1A2C0] using norm_firstFamilyB1A2_le_two hμ x y,
    norm_firstFamilyB1A2D1Y_le hμ hx hy hxy,
    norm_firstFamilyB1A2D2Y_le hμ hx hy hxy,
    norm_firstFamilyB1A2D3Y_le hμ hx hy hxy⟩

/-- Every mixed coordinate estimate through total order three. -/
theorem norm_mixedIteratedDeriv_firstFamilyB1A2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1 (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) x‖ ≤
      firstFamilyB1A2C2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 2 (fun t => iteratedDeriv 1 (fun s => firstFamilyB1A2 μ t s) y) x‖ ≤
      firstFamilyB1A2C3 / frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 1 (fun t => iteratedDeriv 2 (fun s => firstFamilyB1A2 μ t s) y) x‖ ≤
      firstFamilyB1A2C3 / frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_one_one_firstFamilyB1A2 hμ,
    mixedDeriv_two_one_firstFamilyB1A2 hμ,
    mixedDeriv_one_two_firstFamilyB1A2 hμ]
  exact ⟨norm_firstFamilyB1A2XY_le hμ hx hy hxy,
    norm_firstFamilyB1A2X2Y_le hμ hx hy hxy,
    norm_firstFamilyB1A2XY2_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
