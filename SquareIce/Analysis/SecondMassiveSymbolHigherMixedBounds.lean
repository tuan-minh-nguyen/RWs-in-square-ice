import SquareIce.Analysis.SecondMassiveSymbolMixedBounds

/-!
# Order-three mixed and pure-`y` bounds for the second symbol family

One generic `∂_y ∂_x²` estimate is proved directly. The literal `∂_y² ∂_x`
bounds follow by the signed coordinate swap, and the pure-`y` packages are the
already proved pure-`x` packages of the other literal component.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

namespace SecondFamily

set_option maxHeartbeats 800000 in
/-- Generic mass-uniform bound for `∂_y ∂_x²`. -/
theorem norm_secondSymbolOfX2Y_le
    {N N1 N2 Ny Nxy Nx2y : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) (hN1 : ‖N1 x y‖ ≤ 2)
    (hN2 : ‖N2 x y‖ ≤ 2) (hNy : ‖Ny x y‖ ≤ 2) (hNxy : ‖Nxy x y‖ ≤ 2)
    (hNx2y : ‖Nx2y x y‖ ≤ 2) :
    ‖secondSymbolOfX2Y N N1 N2 Ny Nxy Nx2y μ x y‖ ≤
      mixedConstant3 / frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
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
  have hL2x := abs_lambdaD2_le x
  have hN2Ly : ‖N2 x y * (lambdaD1 y : ℂ)‖ ≤ 2 * (2 * r) := by
    calc
      _ = ‖N2 x y‖ * |lambdaD1 y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NxyLx : ‖(2 : ℂ) * Nxy x y * (lambdaD1 x : ℂ)‖ ≤ 2 * 2 * (2 * r) := by
    calc
      _ = 2 * ‖Nxy x y‖ * |lambdaD1 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h4N1LL : ‖(4 : ℂ) * N1 x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ)‖ ≤
      4 * 2 * (2 * r) * (2 * r) := by
    calc
      _ = 4 * ‖N1 x y‖ * |lambdaD1 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNyL2 : ‖Ny x y * (lambdaD2 x : ℂ)‖ ≤ 2 * 2 := by
    calc
      _ = ‖Ny x y‖ * |lambdaD2 x| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NL2Ly : ‖(2 : ℂ) * N x y * (lambdaD2 x : ℂ) * (lambdaD1 y : ℂ)‖ ≤
      2 * (2 * r) * 2 * (2 * r) := by
    calc
      _ = 2 * ‖N x y‖ * |lambdaD2 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NyLx2 : ‖(2 : ℂ) * Ny x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      2 * 2 * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖Ny x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLx2Ly : ‖(6 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 *
      (lambdaD1 y : ℂ)‖ ≤ 6 * (2 * r) * (2 * r) ^ 2 * (2 * r) := by
    calc
      _ = 6 * ‖N x y‖ * |lambdaD1 x| ^ 2 * |lambdaD1 y| := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 := norm_sqrt_mul_div_pow_succ_le_aux (z := Nx2y x y) (A := 2)
    hμ.le hNx2y hc hr hμq hq 0
  have h2 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := N2 x y * (lambdaD1 y : ℂ)) (A := 2 * (2 * r))
    hμ.le hN2Ly hc hr hμq hq 1
  have h3 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (2 : ℂ) * Nxy x y * (lambdaD1 x : ℂ)) (A := 2 * 2 * (2 * r))
    hμ.le h2NxyLx hc hr hμq hq 1
  have h4 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (4 : ℂ) * N1 x y * (lambdaD1 x : ℂ) * (lambdaD1 y : ℂ))
    (A := 4 * 2 * (2 * r) * (2 * r)) hμ.le h4N1LL hc hr hμq hq 2
  have h5 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := Ny x y * (lambdaD2 x : ℂ)) (A := 2 * 2)
    hμ.le hNyL2 hc hr hμq hq 1
  have h6 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (2 : ℂ) * N x y * (lambdaD2 x : ℂ) * (lambdaD1 y : ℂ))
    (A := 2 * (2 * r) * 2 * (2 * r)) hμ.le h2NL2Ly hc hr hμq hq 2
  have h7 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (2 : ℂ) * Ny x y * (lambdaD1 x : ℂ) ^ 2)
    (A := 2 * 2 * (2 * r) ^ 2) hμ.le h2NyLx2 hc hr hμq hq 2
  have h8 := norm_sqrt_mul_div_pow_succ_le_aux
    (z := (6 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 * (lambdaD1 y : ℂ))
    (A := 6 * (2 * r) * (2 * r) ^ 2 * (2 * r)) hμ.le h6NLx2Ly hc hr hμq hq 3
  let a := (Real.sqrt μ : ℂ) * Nx2y x y / (q : ℂ)
  let b := (Real.sqrt μ : ℂ) * N2 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := 2 * (Real.sqrt μ : ℂ) * Nxy x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let e := 4 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  let f := (Real.sqrt μ : ℂ) * Ny x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let g := 2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD2 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  let j := 2 * (Real.sqrt μ : ℂ) * Ny x y * (lambdaD1 x : ℂ) ^ 2 /
    (q : ℂ) ^ 3
  let k := 6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 4
  have ha : ‖a‖ ≤ 2 / Real.sqrt (c * r ^ 2) := by
    simpa only [a, Nat.zero_add, pow_zero, div_one, pow_one] using h1
  have hb : ‖b‖ ≤ ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [b, Nat.reduceAdd, pow_one, mul_assoc] using h2
  have hd : ‖d‖ ≤ ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [d, Nat.reduceAdd, pow_one, mul_assoc, mul_left_comm, mul_comm] using h3
  have he : ‖e‖ ≤ ((4 * 2 * (2 * r) * (2 * r)) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [e, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h4
  have hf : ‖f‖ ≤ ((2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [f, Nat.reduceAdd, pow_one, mul_assoc] using h5
  have hg : ‖g‖ ≤ ((2 * (2 * r) * 2 * (2 * r)) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [g, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h6
  have hj : ‖j‖ ≤ ((2 * 2 * (2 * r) ^ 2) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [j, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h7
  have hk : ‖k‖ ≤ ((6 * (2 * r) * (2 * r) ^ 2 * (2 * r)) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 3 := by
    simpa only [k, show 3 + 1 = 4 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h8
  have htri : ‖a - b - d + e - f + g + j - k‖ ≤
      ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := by
    have hk' := norm_sub_le (a - b - d + e - f + g + j) k
    have hj' := norm_add_le (a - b - d + e - f + g) j
    have hg' := norm_add_le (a - b - d + e - f) g
    have hf' := norm_sub_le (a - b - d + e) f
    have he' := norm_add_le (a - b - d) e
    have hd' := norm_sub_le (a - b) d
    have hb' := norm_sub_le a b
    linarith
  have hba : 2 / Real.sqrt (c * r ^ 2) ≤ (2 * R ^ 2) / (Real.sqrt c * r ^ 3) := by
    rw [hsqrtB]
    calc
      2 / (Real.sqrt c * r) = (2 * r ^ 2) / (Real.sqrt c * r ^ 3) := by
        field_simp [hsc.ne', hr.ne'] <;> ring
      _ ≤ (2 * R ^ 2) / (Real.sqrt c * r ^ 3) := by gcongr
  have hbb : ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ≤
      (4 * R) / (Real.sqrt c * c * r ^ 3) := by
    rw [hsqrtB]
    calc
      ((2 * (2 * r)) / (Real.sqrt c * r)) / (c * r ^ 2) =
          4 / (Real.sqrt c * c * r ^ 2) := by
        field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring
      _ = (4 * r) / (Real.sqrt c * c * r ^ 3) := by
        field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring
      _ ≤ (4 * R) / (Real.sqrt c * c * r ^ 3) := by gcongr
  have hbd : ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ≤
      (8 * R) / (Real.sqrt c * c * r ^ 3) := by
    rw [hsqrtB]
    calc
      ((2 * 2 * (2 * r)) / (Real.sqrt c * r)) / (c * r ^ 2) =
          8 / (Real.sqrt c * c * r ^ 2) := by
        field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring
      _ = (8 * r) / (Real.sqrt c * c * r ^ 3) := by
        field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring
      _ ≤ (8 * R) / (Real.sqrt c * c * r ^ 3) := by gcongr
  change ‖a - b - d + e - f + g + j - k‖ ≤
    (2 * R ^ 2 / Real.sqrt c + (12 * R + 4) / (Real.sqrt c * c) +
      64 / (Real.sqrt c * c ^ 2) + 96 / (Real.sqrt c * c ^ 3)) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := htri
    _ ≤ 2 / Real.sqrt (c * r ^ 2) +
        ((2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((4 * 2 * (2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((2 * 2 * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((6 * (2 * r) * (2 * r) ^ 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add ha hb) hd) he) hf) hg) hj) hk
    _ ≤ (2 * R ^ 2) / (Real.sqrt c * r ^ 3) +
        (4 * R) / (Real.sqrt c * c * r ^ 3) +
        (8 * R) / (Real.sqrt c * c * r ^ 3) +
        ((4 * 2 * (2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((2 * 2 * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 +
        ((6 * (2 * r) * (2 * r) ^ 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 3 := by linarith
    _ = (2 * R ^ 2 / Real.sqrt c + (12 * R + 4) / (Real.sqrt c * c) +
        64 / (Real.sqrt c * c ^ 2) + 96 / (Real.sqrt c * c ^ 3)) / r ^ 3 := by
      rw [hsqrtB]
      field_simp [hsc.ne', hc.ne', hr.ne'] <;> ring

/-- Constants in the existing pure-first-coordinate package. -/
noncomputable def pureXConstant0 : ℝ := 2 / Real.sqrt (4 / Real.pi ^ 2)
noncomputable def pureXConstant1 : ℝ :=
  2 / Real.sqrt (4 / Real.pi ^ 2) +
    4 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2))
noncomputable def pureXConstant2 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
    12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
    16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)
noncomputable def pureXConstant3 : ℝ :=
  2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
    16 * (Real.sqrt 2 * Real.pi) /
      (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
    12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
    96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
    96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)

end SecondFamily

/-- The order-three `∂_y ∂_x²` bound for the literal first component. -/
theorem norm_mixedDeriv_two_one_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_two_one_secondMassiveSymbol1 hμ]
  exact SecondFamily.norm_secondSymbolOfX2Y_le hμ hx hy hxy
    (norm_A1_le_two_mul_radius x y) (norm_secondNumerator1D1_le x y)
    (norm_secondNumerator1D2_le x y) (norm_secondNumerator1Y1_le x y)
    (by simp) (by simp)

/-- The order-three `∂_y ∂_x²` bound for the literal second component. -/
theorem norm_mixedDeriv_two_one_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
      (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_two_one_secondMassiveSymbol2 hμ]
  exact SecondFamily.norm_secondSymbolOfX2Y_le hμ hx hy hxy
    (norm_A2_le_two_mul_radius x y) (norm_secondNumerator2D1_le x y)
    (norm_secondNumerator2D2_le x y) (norm_secondNumerator2Y1_le x y)
    (by simp) (by simp)

/-- Exact swap identifying the other order-three mixed formula. -/
lemma secondSymbolOfXY2_swap1 (μ x y : ℝ) :
    secondSymbolOfXY2 Transverse.A1 secondNumerator1D1 secondNumerator1Y1
        secondNumerator1XY secondNumerator1Y2 secondNumerator1XY2 μ x y =
      -secondSymbolOfX2Y Transverse.A2 secondNumerator2D1 secondNumerator2D2
        secondNumerator2Y1 secondNumerator2XY secondNumerator2X2Y μ y x := by
  have hQ : massiveDenominator μ x y = massiveDenominator μ y x := by
    unfold massiveDenominator massiveLambda
    ring
  simp only [secondSymbolOfXY2, secondSymbolOfX2Y, Transverse.A1, Transverse.A2,
    secondNumerator1D1, secondNumerator1D2, secondNumerator1Y1,
    secondNumerator1Y2, secondNumerator1XY, secondNumerator1XY2,
    secondNumerator2D1, secondNumerator2D2, secondNumerator2Y1,
    secondNumerator2XY, secondNumerator2X2Y]
  rw [← hQ]
  ring

lemma secondSymbolOfXY2_swap2 (μ x y : ℝ) :
    secondSymbolOfXY2 Transverse.A2 secondNumerator2D1 secondNumerator2Y1
        secondNumerator2XY secondNumerator2Y2 secondNumerator2XY2 μ x y =
      -secondSymbolOfX2Y Transverse.A1 secondNumerator1D1 secondNumerator1D2
        secondNumerator1Y1 secondNumerator1XY secondNumerator1X2Y μ y x := by
  have hQ : massiveDenominator μ x y = massiveDenominator μ y x := by
    unfold massiveDenominator massiveLambda
    ring
  simp only [secondSymbolOfXY2, secondSymbolOfX2Y, Transverse.A1, Transverse.A2,
    secondNumerator1D1, secondNumerator1D2, secondNumerator1Y1,
    secondNumerator1XY, secondNumerator1X2Y, secondNumerator2D1,
    secondNumerator2D2, secondNumerator2Y1, secondNumerator2Y2,
    secondNumerator2XY, secondNumerator2XY2]
  rw [← hQ]
  ring

/-- The `∂_y² ∂_x` bound for the literal first component, by the exact swap. -/
theorem norm_mixedDeriv_one_two_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  have hxy' : (y, x) ≠ 0 := by
    intro h
    apply hxy
    have hx0 : x = 0 := congrArg Prod.snd h
    have hy0 : y = 0 := congrArg Prod.fst h
    simp [hx0, hy0]
  rw [mixedDeriv_one_two_secondMassiveSymbol1 hμ, secondSymbolOfXY2_swap1,
    norm_neg, ← mixedDeriv_two_one_secondMassiveSymbol2 hμ y x]
  simpa only [frequencyRadius_comm y x] using
    norm_mixedDeriv_two_one_secondMassiveSymbol2 hμ hy hx hxy'

/-- The `∂_y² ∂_x` bound for the literal second component, by the exact swap. -/
theorem norm_mixedDeriv_one_two_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 2
      (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
      SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  have hxy' : (y, x) ≠ 0 := by
    intro h
    apply hxy
    have hx0 : x = 0 := congrArg Prod.snd h
    have hy0 : y = 0 := congrArg Prod.fst h
    simp [hx0, hy0]
  rw [mixedDeriv_one_two_secondMassiveSymbol2 hμ, secondSymbolOfXY2_swap2,
    norm_neg, ← mixedDeriv_two_one_secondMassiveSymbol1 hμ y x]
  simpa only [frequencyRadius_comm y x] using
    norm_mixedDeriv_two_one_secondMassiveSymbol1 hμ hy hx hxy'

/-- All pure-`y` estimates through order three for the first component. -/
theorem norm_iteratedDeriv_secondMassiveSymbol1_y {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => secondMassiveSymbol1 μ x t) y‖ ≤
        SecondFamily.pureXConstant0 ∧
    ‖iteratedDeriv 1 (fun t => secondMassiveSymbol1 μ x t) y‖ ≤
        SecondFamily.pureXConstant1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => secondMassiveSymbol1 μ x t) y‖ ≤
        SecondFamily.pureXConstant2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => secondMassiveSymbol1 μ x t) y‖ ≤
        SecondFamily.pureXConstant3 / frequencyRadius x y ^ 3 := by
  have hxy' : (y, x) ≠ 0 := by
    intro h
    apply hxy
    have hx0 : x = 0 := congrArg Prod.snd h
    have hy0 : y = 0 := congrArg Prod.fst h
    simp [hx0, hy0]
  have h := norm_iteratedDeriv_secondMassiveSymbol2 hμ hy hx hxy'
  simpa only [SecondFamily.pureXConstant0, SecondFamily.pureXConstant1,
    SecondFamily.pureXConstant2, SecondFamily.pureXConstant3,
    iteratedDeriv_secondMassiveSymbol1_y, norm_neg, frequencyRadius_comm y x] using h

/-- All pure-`y` estimates through order three for the second component. -/
theorem norm_iteratedDeriv_secondMassiveSymbol2_y {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => secondMassiveSymbol2 μ x t) y‖ ≤
        SecondFamily.pureXConstant0 ∧
    ‖iteratedDeriv 1 (fun t => secondMassiveSymbol2 μ x t) y‖ ≤
        SecondFamily.pureXConstant1 / frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => secondMassiveSymbol2 μ x t) y‖ ≤
        SecondFamily.pureXConstant2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => secondMassiveSymbol2 μ x t) y‖ ≤
        SecondFamily.pureXConstant3 / frequencyRadius x y ^ 3 := by
  have hxy' : (y, x) ≠ 0 := by
    intro h
    apply hxy
    have hx0 : x = 0 := congrArg Prod.snd h
    have hy0 : y = 0 := congrArg Prod.fst h
    simp [hx0, hy0]
  have h := norm_iteratedDeriv_secondMassiveSymbol1 hμ hy hx hxy'
  simpa only [SecondFamily.pureXConstant0, SecondFamily.pureXConstant1,
    SecondFamily.pureXConstant2, SecondFamily.pureXConstant3,
    iteratedDeriv_secondMassiveSymbol2_y, norm_neg, frequencyRadius_comm y x] using h

/-- The three mixed estimates for the first component, in nested-derivative form. -/
theorem norm_mixedIteratedDeriv_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 2
        (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol1 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  exact ⟨norm_mixedDeriv_one_one_secondMassiveSymbol1 hμ hx hy hxy,
    norm_mixedDeriv_two_one_secondMassiveSymbol1 hμ hx hy hxy,
    norm_mixedDeriv_one_two_secondMassiveSymbol1 hμ hx hy hxy⟩

/-- The three mixed estimates for the second component, in nested-derivative form. -/
theorem norm_mixedIteratedDeriv_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant2 / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 2 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 2
        (fun t => iteratedDeriv 1 (fun s => secondMassiveSymbol2 μ s t) x) y‖ ≤
        SecondFamily.mixedConstant3 / frequencyRadius x y ^ 3 := by
  exact ⟨norm_mixedDeriv_one_one_secondMassiveSymbol2 hμ hx hy hxy,
    norm_mixedDeriv_two_one_secondMassiveSymbol2 hμ hx hy hxy,
    norm_mixedDeriv_one_two_secondMassiveSymbol2 hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
