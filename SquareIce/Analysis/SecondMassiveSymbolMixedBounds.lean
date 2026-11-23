import SquareIce.Analysis.SecondMassiveSymbolMixedDerivatives
import SquareIce.Analysis.MassiveSymbolYBounds

/-!
# Mass-uniform estimates for second-family mixed partials

The mass factor is allocated against one inverse-denominator factor before the
remaining denominator powers are estimated by `massiveLambda_lower`. The
resulting constants are independent of `μ > 0`. We also transport pure `y`
derivatives through the exact signed coordinate swap of the two components.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

namespace SecondFamily

/-- One inverse denominator absorbs the square-root mass factor. -/
lemma norm_sqrt_mul_div_pow_succ_le_aux {z : ℂ} {A μ q c r : ℝ}
    (hμ : 0 ≤ μ) (hz : ‖z‖ ≤ A) (hc : 0 < c) (hr : 0 < r)
    (hμq : μ ≤ q) (hq : c * r ^ 2 ≤ q) (k : ℕ) :
    ‖(Real.sqrt μ : ℂ) * z / (q : ℂ) ^ (k + 1)‖ ≤
      (A / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ k := by
  have hA : 0 ≤ A := (norm_nonneg z).trans hz
  have hB : 0 < c * r ^ 2 := mul_pos hc (sq_pos_of_pos hr)
  have hqpos : 0 < q := hB.trans_le hq
  have hsμq : Real.sqrt μ ≤ Real.sqrt q := Real.sqrt_le_sqrt hμq
  have hsBq : Real.sqrt (c * r ^ 2) ≤ Real.sqrt q := Real.sqrt_le_sqrt hq
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hsB : 0 < Real.sqrt (c * r ^ 2) := Real.sqrt_pos.2 hB
  have hqsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hqpos.le
  have hdiv : Real.sqrt q / q = 1 / Real.sqrt q := by
    field_simp [hqpos.ne', hsq.ne']
    nlinarith [hqsq]
  have hbase : Real.sqrt μ * ‖z‖ / q ≤ A / Real.sqrt (c * r ^ 2) := by
    calc
      Real.sqrt μ * ‖z‖ / q ≤ Real.sqrt q * A / q := by gcongr
      _ = A / Real.sqrt q := by
        calc
          Real.sqrt q * A / q = A * (Real.sqrt q / q) := by ring
          _ = A * (1 / Real.sqrt q) := by rw [hdiv]
          _ = A / Real.sqrt q := by ring
      _ ≤ A / Real.sqrt (c * r ^ 2) := by gcongr
  rw [norm_div, norm_mul, norm_pow]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hqpos]
  calc
    Real.sqrt μ * ‖z‖ / q ^ (k + 1) =
        (Real.sqrt μ * ‖z‖ / q) / q ^ k := by
      rw [pow_succ]
      field_simp
      <;> ring
    _ ≤ (A / Real.sqrt (c * r ^ 2)) / q ^ k := by gcongr
    _ ≤ (A / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ k := by
      have hqk : (c * r ^ 2) ^ k ≤ q ^ k := by gcongr
      have hnonneg : 0 ≤ A / Real.sqrt (c * r ^ 2) := div_nonneg hA hsB.le
      gcongr

/-- Explicit common constant for the order-two mixed estimate. -/
noncomputable def mixedConstant2 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
    8 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
    16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)

/-- Explicit common constant for the two order-three mixed estimates. -/
noncomputable def mixedConstant3 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
    (12 * (Real.sqrt 2 * Real.pi) + 4) /
      (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
    64 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
    96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)

/-- Generic mass-uniform bound for `∂_y ∂_x`. -/
theorem norm_secondSymbolOfXY_le {N N1 Ny Nxy : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hxy : (x, y) ≠ 0) (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y)
    (hN1 : ‖N1 x y‖ ≤ 2) (hNy : ‖Ny x y‖ ≤ 2) (hNxy : ‖Nxy x y‖ ≤ 2) :
    ‖secondSymbolOfXY N N1 Ny Nxy μ x y‖ ≤
      mixedConstant2 / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hμq : μ ≤ q := by
    dsimp [q]
    unfold massiveDenominator
    linarith [massiveLambda_nonneg x y]
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith [massiveLambda_lower hx hy]
  have hsqrtB : Real.sqrt (c * r ^ 2) = Real.sqrt c * r := by
    calc
      Real.sqrt (c * r ^ 2) = Real.sqrt c * Real.sqrt (r ^ 2) :=
        Real.sqrt_mul hc.le _
      _ = Real.sqrt c * r := by rw [Real.sqrt_sq hr.le]
  have hLx := abs_lambdaD1_le_radius x y
  have hLy := abs_lambdaD1_right_le_radius x y
  have hN1Ly : ‖N1 x y * (lambdaD1 y : ℂ)‖ ≤ 2 * (2 * r) := by
    calc
      _ = ‖N1 x y‖ * |lambdaD1 y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNyLx : ‖Ny x y * (lambdaD1 x : ℂ)‖ ≤ 2 * (2 * r) := by
    calc
      _ = ‖Ny x y‖ * |lambdaD1 x| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NL : ‖(2 : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ)‖ ≤
      2 * (2 * r) * (2 * r) * (2 * r) := by
    calc
      _ = 2 * ‖N x y‖ * |lambdaD1 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 := norm_sqrt_mul_div_pow_succ_le_aux (z := Nxy x y) (A := 2)
    hμ.le hNxy hc hr hμq hq 0
  have h2 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := N1 x y * (lambdaD1 y : ℂ)) (A := 2 * (2 * r))
    hμ.le hN1Ly hc hr hμq hq 1
  have h3 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := Ny x y * (lambdaD1 x : ℂ)) (A := 2 * (2 * r))
    hμ.le hNyLx hc hr hμq hq 1
  have h4 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (2 : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ))
    (A := 2 * (2 * r) * (2 * r) * (2 * r)) hμ.le h2NL hc hr hμq hq 2
  let a := (Real.sqrt μ : ℂ) * Nxy x y / (q : ℂ)
  let b := (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := (Real.sqrt μ : ℂ) * Ny x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let e := 2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  have ha : ‖a‖ ≤ 2 / Real.sqrt (c * r ^ 2) := by
    simpa only [a, Nat.zero_add, pow_zero, div_one, pow_one] using h1
  have hb : ‖b‖ ≤ ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [b, Nat.reduceAdd, pow_one, mul_assoc] using h2
  have hd : ‖d‖ ≤ ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [d, Nat.reduceAdd, pow_one, mul_assoc] using h3
  have he : ‖e‖ ≤ ((2 * (2 * r) * (2 * r) * (2 * r)) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [e, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h4
  have htri : ‖a - b - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
    have he' := norm_add_le (a - b - d) e
    have hd' := norm_sub_le (a - b) d
    have hb' := norm_sub_le a b
    linarith
  have haR : 2 / Real.sqrt (c * r ^ 2) ≤ (2 * R) / (Real.sqrt c * r ^ 2) := by
    rw [hsqrtB]
    calc
      2 / (Real.sqrt c * r) = (2 * r) / (Real.sqrt c * r ^ 2) := by
        field_simp [hsc.ne', hr.ne'] <;> ring
      _ ≤ (2 * R) / (Real.sqrt c * r ^ 2) := by gcongr
  change ‖a - b - d + e‖ ≤
    (2 * R / Real.sqrt c + 8 / (Real.sqrt c * c) +
      16 / (Real.sqrt c * c ^ 2)) / r ^ 2
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := htri
    _ ≤ 2 / Real.sqrt (c * r ^ 2) +
        ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * (2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 := by exact add_le_add (add_le_add (add_le_add ha hb) hd) he
    _ ≤ (2 * R) / (Real.sqrt c * r ^ 2) +
        ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * (2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 := by linarith
    _ = (2 * R / Real.sqrt c + 8 / (Real.sqrt c * c) +
        16 / (Real.sqrt c * c ^ 2)) / r ^ 2 := by
      rw [hsqrtB]
      field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring

end SecondFamily

/-! ### Uniform bounds for the literal numerator jets -/

lemma norm_secondNumerator1Y1_le (x y : ℝ) : ‖secondNumerator1Y1 x y‖ ≤ 2 := by
  simpa [secondNumerator1Y1, norm_mul, norm_unitExp] using norm_unitExp_add_one_le x
lemma norm_secondNumerator1Y2_le (x y : ℝ) : ‖secondNumerator1Y2 x y‖ ≤ 2 := by
  simpa [secondNumerator1Y2, norm_mul, norm_unitExp] using norm_unitExp_add_one_le x
lemma norm_secondNumerator1Y3_le (x y : ℝ) : ‖secondNumerator1Y3 x y‖ ≤ 2 := by
  simpa [secondNumerator1Y3, norm_mul, norm_unitExp] using norm_unitExp_add_one_le x

lemma norm_secondNumerator2Y1_le (x y : ℝ) : ‖secondNumerator2Y1 x y‖ ≤ 2 := by
  calc
    ‖secondNumerator2Y1 x y‖ = ‖unitExp x - 1‖ * ‖unitExp y * Complex.I‖ := by
      rw [secondNumerator2Y1, norm_mul, norm_neg]
    _ = ‖unitExp x - 1‖ := by simp [norm_mul, norm_unitExp]
    _ ≤ 2 := norm_unitExp_sub_one_le_two x
lemma norm_secondNumerator2Y2_le (x y : ℝ) : ‖secondNumerator2Y2 x y‖ ≤ 2 := by
  simpa [secondNumerator2Y2, norm_mul, norm_unitExp] using norm_unitExp_sub_one_le_two x
lemma norm_secondNumerator2Y3_le (x y : ℝ) : ‖secondNumerator2Y3 x y‖ ≤ 2 := by
  simpa [secondNumerator2Y3, norm_mul, norm_unitExp] using norm_unitExp_sub_one_le_two x

@[simp] lemma norm_secondNumerator1XY (x y : ℝ) : ‖secondNumerator1XY x y‖ = 1 := by
  simp [secondNumerator1XY, norm_mul, norm_unitExp]
@[simp] lemma norm_secondNumerator1X2Y (x y : ℝ) : ‖secondNumerator1X2Y x y‖ = 1 := by
  simp [secondNumerator1X2Y, norm_mul, norm_unitExp]
@[simp] lemma norm_secondNumerator1XY2 (x y : ℝ) : ‖secondNumerator1XY2 x y‖ = 1 := by
  simp [secondNumerator1XY2, norm_mul, norm_unitExp]
@[simp] lemma norm_secondNumerator2XY (x y : ℝ) : ‖secondNumerator2XY x y‖ = 1 := by
  simp [secondNumerator2XY, norm_mul, norm_unitExp]
@[simp] lemma norm_secondNumerator2X2Y (x y : ℝ) : ‖secondNumerator2X2Y x y‖ = 1 := by
  simp [secondNumerator2X2Y, norm_mul, norm_unitExp]
@[simp] lemma norm_secondNumerator2XY2 (x y : ℝ) : ‖secondNumerator2XY2 x y‖ = 1 := by
  simp [secondNumerator2XY2, norm_mul, norm_unitExp]

/-- Nested derivatives in `y` are the negatives of the swapped component's
nested derivatives in `x`. -/
lemma iteratedDeriv_secondMassiveSymbol1_y (μ x y : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => secondMassiveSymbol1 μ x t) y =
      -iteratedDeriv n (fun t => secondMassiveSymbol2 μ t x) y := by
  have hfun : (fun t => secondMassiveSymbol1 μ x t) =
      (fun t => -secondMassiveSymbol2 μ t x) := by
    funext t
    exact secondMassiveSymbol1_swap μ x t
  rw [hfun, iteratedDeriv_fun_neg]

lemma iteratedDeriv_secondMassiveSymbol2_y (μ x y : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => secondMassiveSymbol2 μ x t) y =
      -iteratedDeriv n (fun t => secondMassiveSymbol1 μ t x) y := by
  have hfun : (fun t => secondMassiveSymbol2 μ x t) =
      (fun t => -secondMassiveSymbol1 μ t x) := by
    funext t
    exact secondMassiveSymbol2_swap μ x t
  rw [hfun, iteratedDeriv_fun_neg]

/-- The order-two mixed bound for the literal first component. -/
theorem norm_mixedDeriv_one_one_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant2 / frequencyRadius x y ^ 2 := by
  rw [mixedDeriv_one_one_secondMassiveSymbol1 hμ]
  exact SecondFamily.norm_secondSymbolOfXY_le hμ hx hy hxy
    (norm_A1_le_two_mul_radius x y) (norm_secondNumerator1D1_le x y)
    (norm_secondNumerator1Y1_le x y) (by simp)

/-- The order-two mixed bound for the literal second component. -/
theorem norm_mixedDeriv_one_one_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant2 / frequencyRadius x y ^ 2 := by
  rw [mixedDeriv_one_one_secondMassiveSymbol2 hμ]
  exact SecondFamily.norm_secondSymbolOfXY_le hμ hx hy hxy
    (norm_A2_le_two_mul_radius x y) (norm_secondNumerator2D1_le x y)
    (norm_secondNumerator2Y1_le x y) (by simp)

end
end MassiveMultiplier
end SquareIce
