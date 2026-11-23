import SquareIce.Analysis.MassiveSymbolMixedDerivatives

/-!
# Mass-uniform Mikhlin bounds for the mixed first-symbol partials

These estimates, together with `norm_iteratedDeriv_firstMassiveSymbol` and
`norm_iteratedDeriv_firstMassiveSymbol_y`, cover every coordinate multi-index
of total order at most three for the first-family symbol on the fundamental
square, away from the origin.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- Bound for `∂_y ∂_x`, uniformly in `μ > 0`. -/
theorem norm_firstMassiveSymbolXY_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolXY μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hNY1 := norm_numeratorY1_le_radius x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy := abs_lambdaD1_right_le_radius x y
  have hNXY : ‖numeratorXY x y‖ ≤ 2 := by simp
  have hN1Ly : ‖numeratorD1 x y * (lambdaD1 y : ℂ)‖ ≤ (2 * r) * (2 * r) := by
    calc
      _ = ‖numeratorD1 x y‖ * |lambdaD1 y| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNY1Lx : ‖numeratorY1 x y * (lambdaD1 x : ℂ)‖ ≤ (2 * r) * (2 * r) := by
    calc
      _ = ‖numeratorY1 x y‖ * |lambdaD1 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NL : ‖(2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
      (lambdaD1 y : ℂ)‖ ≤ 2 * r ^ 2 * (2 * r) * (2 * r) := by
    calc
      _ = 2 * ‖massiveNumerator x y‖ * |lambdaD1 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 : ‖numeratorXY x y / (q : ℂ)‖ ≤ 2 / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hNXY 1
  have h2 := norm_div_denominator_pow_le hμ hx hy hxy hN1Ly 2
  have h3 := norm_div_denominator_pow_le hμ hx hy hxy hNY1Lx 2
  have h4 := norm_div_denominator_pow_le hμ hx hy hxy h2NL 3
  let a := numeratorXY x y / (q : ℂ)
  let b := numeratorD1 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := numeratorY1 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let e := (2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  have htri : ‖a - b - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
    have he := norm_add_le (a - b - d) e
    have hd := norm_sub_le (a - b) d
    have hb := norm_sub_le a b
    linarith
  change ‖a - b - d + e‖ ≤ (2 * c⁻¹ + 8 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := htri
    _ ≤ 2 / (c * r ^ 2) + ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (2 * c⁻¹ + 8 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2 := by
      field_simp <;> ring

/-- Bound for `∂_y ∂_x²`, uniformly in `μ > 0`. -/
theorem norm_firstMassiveSymbolX2Y_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolX2Y μ x y‖ ≤
      (4 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (8 * Real.pi + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hN2 := norm_numeratorD2_le x hy
  have hNY1 := norm_numeratorY1_le_radius x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy := abs_lambdaD1_right_le_radius x y
  have hL2x := abs_lambdaD2_le x
  have hNXY : ‖numeratorXY x y‖ ≤ 2 := by simp
  have hN2LY : ‖numeratorD2 x y * (lambdaD1 y : ℂ)‖ ≤
      (4 * Real.pi) * (2 * r) := by
    calc
      _ = ‖numeratorD2 x y‖ * |lambdaD1 y| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NXYLX : ‖(2 : ℂ) * numeratorXY x y * (lambdaD1 x : ℂ)‖ ≤
      2 * 2 * (2 * r) := by
    calc
      _ = 2 * ‖numeratorXY x y‖ * |lambdaD1 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h4N1LL : ‖(4 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ) *
      (lambdaD1 y : ℂ)‖ ≤ 4 * (2 * r) * (2 * r) * (2 * r) := by
    calc
      _ = 4 * ‖numeratorD1 x y‖ * |lambdaD1 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNY1L2 : ‖numeratorY1 x y * (lambdaD2 x : ℂ)‖ ≤ (2 * r) * 2 := by
    calc
      _ = ‖numeratorY1 x y‖ * |lambdaD2 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NL2LY : ‖(2 : ℂ) * massiveNumerator x y * (lambdaD2 x : ℂ) *
      (lambdaD1 y : ℂ)‖ ≤ 2 * r ^ 2 * 2 * (2 * r) := by
    calc
      _ = 2 * ‖massiveNumerator x y‖ * |lambdaD2 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NY1LX2 : ‖(2 : ℂ) * numeratorY1 x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      2 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖numeratorY1 x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLX2LY : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2 *
      (lambdaD1 y : ℂ)‖ ≤ 6 * r ^ 2 * (2 * r) ^ 2 * (2 * r) := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 x| ^ 2 * |lambdaD1 y| := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hN2XY : ‖numeratorX2Y x y‖ ≤ 4 := by simp
  have h1 : ‖numeratorX2Y x y / (q : ℂ)‖ ≤ 4 / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hN2XY 1
  have h2 := norm_div_denominator_pow_le hμ hx hy hxy hN2LY 2
  have h3 := norm_div_denominator_pow_le hμ hx hy hxy h2NXYLX 2
  have h4 := norm_div_denominator_pow_le hμ hx hy hxy h4N1LL 3
  have h5 := norm_div_denominator_pow_le hμ hx hy hxy hNY1L2 2
  have h6 := norm_div_denominator_pow_le hμ hx hy hxy h2NL2LY 3
  have h7 := norm_div_denominator_pow_le hμ hx hy hxy h2NY1LX2 3
  have h8 := norm_div_denominator_pow_le hμ hx hy hxy h6NLX2LY 4
  have hb1 : 4 / (c * r ^ 2) ≤ (4 * R) / (c * r ^ 3) :=
    div_square_le_div_cube_mul_y (by norm_num) hc hr hrR
  let a := numeratorX2Y x y / (q : ℂ)
  let b := numeratorD2 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := (2 : ℂ) * numeratorXY x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let e := (4 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  let f := numeratorY1 x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let g := (2 : ℂ) * massiveNumerator x y * (lambdaD2 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  let j := (2 : ℂ) * numeratorY1 x y * (lambdaD1 x : ℂ) ^ 2 / (q : ℂ) ^ 3
  let k := (6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2 *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 4
  have htri : ‖a - b - d + e - f + g + j - k‖ ≤
      ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := by
    have hk := norm_sub_le (a - b - d + e - f + g + j) k
    have hj := norm_add_le (a - b - d + e - f + g) j
    have hg := norm_add_le (a - b - d + e - f) g
    have hf := norm_sub_le (a - b - d + e) f
    have he := norm_add_le (a - b - d) e
    have hd := norm_sub_le (a - b) d
    have hb := norm_sub_le a b
    linarith
  change ‖a - b - d + e - f + g + j - k‖ ≤
    (4 * R * c⁻¹ + (8 * Real.pi + 12) * c⁻¹ ^ 2 +
      56 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := htri
    _ ≤ 4 / (c * r ^ 2) +
        ((4 * Real.pi) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (4 * (2 * r) * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 +
        ((2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * 2 * (2 * r)) / (c * r ^ 2) ^ 3 +
        (2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 2 * (2 * r)) / (c * r ^ 2) ^ 4 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h1 h2) h3) h4) h5) h6) h7) h8
    _ ≤ (4 * R) / (c * r ^ 3) +
        ((4 * Real.pi) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        (4 * (2 * r) * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 +
        ((2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * 2 * (2 * r)) / (c * r ^ 2) ^ 3 +
        (2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 2 * (2 * r)) / (c * r ^ 2) ^ 4 := by
      linarith
    _ = (4 * R * c⁻¹ + (8 * Real.pi + 12) * c⁻¹ ^ 2 +
      56 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3 := by
      field_simp <;> ring

/-- Bound for `∂_y² ∂_x`, uniformly in `μ > 0`. -/
theorem norm_firstMassiveSymbolXY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolXY2 μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (4 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hNY1 := norm_numeratorY1_le_radius x y
  have hNY2 := norm_numeratorY2_le_radius x y
  have hLx := abs_lambdaD1_le_radius x y
  have hLy := abs_lambdaD1_right_le_radius x y
  have hL2y := abs_lambdaD2_le y
  have hNXY : ‖numeratorXY x y‖ ≤ 2 := by simp
  have h2NXYLY : ‖(2 : ℂ) * numeratorXY x y * (lambdaD1 y : ℂ)‖ ≤
      2 * 2 * (2 * r) := by
    calc
      _ = 2 * ‖numeratorXY x y‖ * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hN1L2Y : ‖numeratorD1 x y * (lambdaD2 y : ℂ)‖ ≤ (2 * r) * 2 := by
    calc
      _ = ‖numeratorD1 x y‖ * |lambdaD2 y| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNY2LX : ‖numeratorY2 x y * (lambdaD1 x : ℂ)‖ ≤ (2 * r) * (2 * r) := by
    calc
      _ = ‖numeratorY2 x y‖ * |lambdaD1 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2N1LY2 : ‖(2 : ℂ) * numeratorD1 x y * (lambdaD1 y : ℂ) ^ 2‖ ≤
      2 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖numeratorD1 x y‖ * |lambdaD1 y| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h4NY1LL : ‖(4 : ℂ) * numeratorY1 x y * (lambdaD1 x : ℂ) *
      (lambdaD1 y : ℂ)‖ ≤ 4 * (2 * r) * (2 * r) * (2 * r) := by
    calc
      _ = 4 * ‖numeratorY1 x y‖ * |lambdaD1 x| * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NLXL2 : ‖(2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
      (lambdaD2 y : ℂ)‖ ≤ 2 * r ^ 2 * (2 * r) * 2 := by
    calc
      _ = 2 * ‖massiveNumerator x y‖ * |lambdaD1 x| * |lambdaD2 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLXLY2 : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
      (lambdaD1 y : ℂ) ^ 2‖ ≤ 6 * r ^ 2 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 x| * |lambdaD1 y| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNXY2 : ‖numeratorXY2 x y‖ ≤ 2 := by simp
  have h1 : ‖numeratorXY2 x y / (q : ℂ)‖ ≤ 2 / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hNXY2 1
  have h2 := norm_div_denominator_pow_le hμ hx hy hxy h2NXYLY 2
  have h3 := norm_div_denominator_pow_le hμ hx hy hxy hN1L2Y 2
  have h4 := norm_div_denominator_pow_le hμ hx hy hxy hNY2LX 2
  have h5 := norm_div_denominator_pow_le hμ hx hy hxy h2N1LY2 3
  have h6 := norm_div_denominator_pow_le hμ hx hy hxy h4NY1LL 3
  have h7 := norm_div_denominator_pow_le hμ hx hy hxy h2NLXL2 3
  have h8 := norm_div_denominator_pow_le hμ hx hy hxy h6NLXLY2 4
  have hb1 : 2 / (c * r ^ 2) ≤ (2 * R) / (c * r ^ 3) :=
    div_square_le_div_cube_mul_y (by norm_num) hc hr hrR
  have hb4 : ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 ≤
      (4 * R) / (c ^ 2 * r ^ 3) := by
    calc
      ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 = 4 / (c ^ 2 * r ^ 2) := by
        field_simp <;> ring
      _ ≤ 4 * R / (c ^ 2 * r ^ 3) :=
        div_square_le_div_cube_mul_y (by norm_num) (by positivity) hr hrR
  let a := numeratorXY2 x y / (q : ℂ)
  let b := (2 : ℂ) * numeratorXY x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := numeratorD1 x y * (lambdaD2 y : ℂ) / (q : ℂ) ^ 2
  let e := numeratorY2 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let f := (2 : ℂ) * numeratorD1 x y * (lambdaD1 y : ℂ) ^ 2 / (q : ℂ) ^ 3
  let g := (4 : ℂ) * numeratorY1 x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) / (q : ℂ) ^ 3
  let j := (2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
    (lambdaD2 y : ℂ) / (q : ℂ) ^ 3
  let k := (6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
    (lambdaD1 y : ℂ) ^ 2 / (q : ℂ) ^ 4
  have htri : ‖a - b - d - e + f + g + j - k‖ ≤
      ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := by
    have hk := norm_sub_le (a - b - d - e + f + g + j) k
    have hj := norm_add_le (a - b - d - e + f + g) j
    have hg := norm_add_le (a - b - d - e + f) g
    have hf := norm_add_le (a - b - d - e) f
    have he := norm_sub_le (a - b - d) e
    have hd := norm_sub_le (a - b) d
    have hb := norm_sub_le a b
    linarith
  change ‖a - b - d - e + f + g + j - k‖ ≤
    (2 * R * c⁻¹ + (4 * R + 12) * c⁻¹ ^ 2 +
      56 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ + ‖k‖ := htri
    _ ≤ 2 / (c * r ^ 2) +
        (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        ((2 * r) * 2) / (c * r ^ 2) ^ 2 +
        ((2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (4 * (2 * r) * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 +
        (2 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 4 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h1 h2) h3) h4) h5) h6) h7) h8
    _ ≤ (2 * R) / (c * r ^ 3) +
        (2 * 2 * (2 * r)) / (c * r ^ 2) ^ 2 +
        ((2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (4 * R) / (c ^ 2 * r ^ 3) +
        (2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (4 * (2 * r) * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 3 +
        (2 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 4 := by
      linarith
    _ = (2 * R * c⁻¹ + (4 * R + 12) * c⁻¹ ^ 2 +
      56 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3 := by
      field_simp <;> ring

/-- The three mixed estimates in their nested `iteratedDeriv` form. -/
theorem norm_mixedIteratedDeriv_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 1
        (fun t => iteratedDeriv 2 (fun s => firstMassiveSymbol μ s t) x) y‖ ≤
      (4 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (8 * Real.pi + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 ∧
    ‖iteratedDeriv 2
        (fun t => iteratedDeriv 1 (fun s => firstMassiveSymbol μ s t) x) y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (4 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        56 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
        frequencyRadius x y ^ 3 := by
  rw [mixedDeriv_one_one_firstMassiveSymbol hμ,
    mixedDeriv_two_one_firstMassiveSymbol hμ,
    mixedDeriv_one_two_firstMassiveSymbol hμ]
  exact ⟨norm_firstMassiveSymbolXY_le hμ hx hy hxy,
    norm_firstMassiveSymbolX2Y_le hμ hx hy hxy,
    norm_firstMassiveSymbolXY2_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
