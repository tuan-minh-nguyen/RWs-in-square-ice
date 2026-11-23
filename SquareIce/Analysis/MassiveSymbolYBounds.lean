import SquareIce.Analysis.MassiveSymbolYDerivatives

/-!
# Mass-uniform bounds for the pure `θ₂` derivatives

On `[-π,π]² \ {(0,0)}`, the exact derivatives from
`MassiveSymbolYDerivatives` satisfy explicit Mikhlin-type bounds through order
three.  The constants are uniform in `μ > 0`; no bound on `μ` is hidden in a
hypothesized constant.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

private lemma norm_div_real_pow_le_y {z : ℂ} {A q c r : ℝ}
    (hz : ‖z‖ ≤ A) (hc : 0 < c) (hr : 0 < r) (hq : c * r ^ 2 ≤ q) (k : ℕ) :
    ‖z / (q : ℂ) ^ k‖ ≤ A / (c * r ^ 2) ^ k := by
  have hA : 0 ≤ A := (norm_nonneg z).trans hz
  have hcr : 0 < c * r ^ 2 := mul_pos hc (sq_pos_of_pos hr)
  have hq0 : 0 < q := hcr.trans_le hq
  have hqk : (c * r ^ 2) ^ k ≤ q ^ k := by gcongr
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  calc
    ‖z‖ / q ^ k ≤ A / q ^ k := by gcongr
    _ ≤ A / (c * r ^ 2) ^ k := by gcongr

lemma norm_div_denominator_pow_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    {z : ℂ} {A : ℝ} (hz : ‖z‖ ≤ A) (k : ℕ) :
    ‖z / (massiveDenominator μ x y : ℂ) ^ k‖ ≤
      A / ((4 / Real.pi ^ 2) * frequencyRadius x y ^ 2) ^ k := by
  apply norm_div_real_pow_le_y hz (by positivity) (frequencyRadius_pos hxy) _ k
  unfold massiveDenominator
  linarith [massiveLambda_lower hx hy]

lemma div_square_le_div_cube_mul_y {A c r R : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r) (hrR : r ≤ R) :
    A / (c * r ^ 2) ≤ A * R / (c * r ^ 3) := by
  have h2 : 0 < c * r ^ 2 := by positivity
  have h3 : 0 < c * r ^ 3 := by positivity
  rw [div_le_div_iff₀ h2 h3]
  calc
    A * (c * r ^ 3) = (A * r) * (c * r ^ 2) := by ring
    _ ≤ (A * R) * (c * r ^ 2) := by gcongr
    _ = A * R * (c * r ^ 2) := by ring

lemma frequencyRadius_comm (x y : ℝ) : frequencyRadius x y = frequencyRadius y x := by
  unfold frequencyRadius
  rw [add_comm]

lemma abs_lambdaD1_right_le_radius (x y : ℝ) :
    |lambdaD1 y| ≤ 2 * frequencyRadius x y := by
  calc
    |lambdaD1 y| ≤ 2 * frequencyRadius y x := abs_lambdaD1_le_radius y x
    _ = 2 * frequencyRadius x y := by rw [frequencyRadius_comm]

@[simp] lemma norm_numeratorY1 (x y : ℝ) :
    ‖numeratorY1 x y‖ = ‖numeratorXFactor x‖ := by
  simp [numeratorY1, norm_mul, norm_unitExp]

@[simp] lemma norm_numeratorY2 (x y : ℝ) :
    ‖numeratorY2 x y‖ = ‖numeratorXFactor x‖ := by
  simp [numeratorY2, norm_mul, norm_unitExp]

@[simp] lemma norm_numeratorY3 (x y : ℝ) :
    ‖numeratorY3 x y‖ = ‖numeratorXFactor x‖ := by
  simp [numeratorY3, norm_mul, norm_unitExp]

lemma norm_numeratorY1_le_radius (x y : ℝ) :
    ‖numeratorY1 x y‖ ≤ 2 * frequencyRadius x y := by
  rw [norm_numeratorY1]
  exact norm_numeratorXFactor_le x y

lemma norm_numeratorY2_le_radius (x y : ℝ) :
    ‖numeratorY2 x y‖ ≤ 2 * frequencyRadius x y := by
  rw [norm_numeratorY2]
  exact norm_numeratorXFactor_le x y

lemma norm_numeratorY3_le_radius (x y : ℝ) :
    ‖numeratorY3 x y‖ ≤ 2 * frequencyRadius x y := by
  rw [norm_numeratorY3]
  exact norm_numeratorXFactor_le x y

/-- First-order pure-`y` bound, uniformly in the mass. -/
theorem norm_firstMassiveSymbolY1_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolY1 μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorY1_le_radius x y
  have hL1 := abs_lambdaD1_right_le_radius x y
  have hNL : ‖massiveNumerator x y * (lambdaD1 y : ℂ)‖ ≤ r ^ 2 * (2 * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hN hL1 (abs_nonneg _) (by positivity)
  have h1 : ‖numeratorY1 x y / (q : ℂ)‖ ≤ (2 * r) / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hN1 1
  have h2 : ‖massiveNumerator x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2‖ ≤
      (r ^ 2 * (2 * r)) / (c * r ^ 2) ^ 2 := by
    exact norm_div_denominator_pow_le hμ hx hy hxy hNL 2
  change ‖numeratorY1 x y / (q : ℂ) -
    massiveNumerator x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2‖ ≤
      (2 * c⁻¹ + 2 * c⁻¹ ^ 2) / r
  calc
    _ ≤ ‖numeratorY1 x y / (q : ℂ)‖ +
        ‖massiveNumerator x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2‖ := norm_sub_le _ _
    _ ≤ (2 * r) / (c * r ^ 2) + (r ^ 2 * (2 * r)) / (c * r ^ 2) ^ 2 :=
      add_le_add h1 h2
    _ = (2 * c⁻¹ + 2 * c⁻¹ ^ 2) / r := by field_simp <;> ring

/-- Second-order pure-`y` bound, uniformly in the mass. -/
theorem norm_firstMassiveSymbolY2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolY2 μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
        frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorY1_le_radius x y
  have hN2 := norm_numeratorY2_le_radius x y
  have hL1 := abs_lambdaD1_right_le_radius x y
  have hL2 := abs_lambdaD2_le y
  have h2N1L : ‖(2 : ℂ) * numeratorY1 x y * (lambdaD1 y : ℂ)‖ ≤
      2 * (2 * r) * (2 * r) := by
    calc
      _ = 2 * ‖numeratorY1 x y‖ * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL2 : ‖massiveNumerator x y * (lambdaD2 y : ℂ)‖ ≤ r ^ 2 * 2 := by
    calc
      _ = ‖massiveNumerator x y‖ * |lambdaD2 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NLsq : ‖(2 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 2‖ ≤
      2 * r ^ 2 * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖massiveNumerator x y‖ * |lambdaD1 y| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 : ‖numeratorY2 x y / (q : ℂ)‖ ≤ (2 * r) / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hN2 1
  have h2 := norm_div_denominator_pow_le hμ hx hy hxy h2N1L 2
  have h3 := norm_div_denominator_pow_le hμ hx hy hxy hNL2 2
  have h4 := norm_div_denominator_pow_le hμ hx hy hxy h2NLsq 3
  have hb1 : (2 * r) / (c * r ^ 2) ≤ (2 * R) / (c * r ^ 2) := by gcongr
  let a := numeratorY2 x y / (q : ℂ)
  let b := (2 : ℂ) * numeratorY1 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := massiveNumerator x y * (lambdaD2 y : ℂ) / (q : ℂ) ^ 2
  let e := (2 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 2 / (q : ℂ) ^ 3
  have htri : ‖a - b - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
    have hadd := norm_add_le (a - b - d) e
    have hsub2 := norm_sub_le (a - b) d
    have hsub1 := norm_sub_le a b
    linarith
  change ‖a - b - d + e‖ ≤ (2 * R * c⁻¹ + 10 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := htri
    _ ≤ (2 * r) / (c * r ^ 2) +
        (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (r ^ 2 * 2) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ ≤ (2 * R) / (c * r ^ 2) +
        (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (r ^ 2 * 2) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 := by linarith
    _ = (2 * R * c⁻¹ + 10 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2 := by
      field_simp <;> ring

set_option maxHeartbeats 800000 in
/-- Third-order pure-`y` bound, uniformly in the mass. -/
theorem norm_firstMassiveSymbolY3_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolY3 μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) ^ 2 * (4 / Real.pi ^ 2)⁻¹ +
        (14 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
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
  have hN1 := norm_numeratorY1_le_radius x y
  have hN2 := norm_numeratorY2_le_radius x y
  have hN3 := norm_numeratorY3_le_radius x y
  have hL1 := abs_lambdaD1_right_le_radius x y
  have hL2 := abs_lambdaD2_le y
  have hL3 := abs_lambdaD3_le y
  have h3N2L : ‖(3 : ℂ) * numeratorY2 x y * (lambdaD1 y : ℂ)‖ ≤
      3 * (2 * r) * (2 * r) := by
    calc
      _ = 3 * ‖numeratorY2 x y‖ * |lambdaD1 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h3N1L2 : ‖(3 : ℂ) * numeratorY1 x y * (lambdaD2 y : ℂ)‖ ≤
      3 * (2 * r) * 2 := by
    calc
      _ = 3 * ‖numeratorY1 x y‖ * |lambdaD2 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6N1Lsq : ‖(6 : ℂ) * numeratorY1 x y * (lambdaD1 y : ℂ) ^ 2‖ ≤
      6 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 6 * ‖numeratorY1 x y‖ * |lambdaD1 y| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL3 : ‖massiveNumerator x y * (lambdaD3 y : ℂ)‖ ≤ r ^ 2 * 2 := by
    calc
      _ = ‖massiveNumerator x y‖ * |lambdaD3 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NL1L2 : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) *
      (lambdaD2 y : ℂ)‖ ≤ 6 * r ^ 2 * (2 * r) * 2 := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 y| * |lambdaD2 y| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLcube : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 3‖ ≤
      6 * r ^ 2 * (2 * r) ^ 3 := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 y| ^ 3 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 : ‖numeratorY3 x y / (q : ℂ)‖ ≤ (2 * r) / (c * r ^ 2) := by
    simpa only [pow_one, r, c, q] using
      norm_div_denominator_pow_le hμ hx hy hxy hN3 1
  have h2 := norm_div_denominator_pow_le hμ hx hy hxy h3N2L 2
  have h3 := norm_div_denominator_pow_le hμ hx hy hxy h3N1L2 2
  have h4 := norm_div_denominator_pow_le hμ hx hy hxy h6N1Lsq 3
  have h5 := norm_div_denominator_pow_le hμ hx hy hxy hNL3 2
  have h6 := norm_div_denominator_pow_le hμ hx hy hxy h6NL1L2 3
  have h7 := norm_div_denominator_pow_le hμ hx hy hxy h6NLcube 4
  have hb1 : (2 * r) / (c * r ^ 2) ≤ (2 * R ^ 2) / (c * r ^ 3) := by
    calc
      (2 * r) / (c * r ^ 2) ≤ (2 * r) * R / (c * r ^ 3) :=
        div_square_le_div_cube_mul_y (by positivity) hc hr hrR
      _ ≤ (2 * R ^ 2) / (c * r ^ 3) := by
        apply (div_le_div_iff_of_pos_right (by positivity)).2
        nlinarith [mul_le_mul_of_nonneg_right hrR hR]
  have hb2 : (3 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 ≤
      (12 * R) / (c ^ 2 * r ^ 3) := by
    calc
      (3 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 = 12 / (c ^ 2 * r ^ 2) := by
        field_simp <;> ring
      _ ≤ 12 * R / (c ^ 2 * r ^ 3) :=
        div_square_le_div_cube_mul_y (by norm_num) (by positivity) hr hrR
  have hb5 : (r ^ 2 * 2) / (c * r ^ 2) ^ 2 ≤ (2 * R) / (c ^ 2 * r ^ 3) := by
    calc
      (r ^ 2 * 2) / (c * r ^ 2) ^ 2 = 2 / (c ^ 2 * r ^ 2) := by
        field_simp <;> ring
      _ ≤ 2 * R / (c ^ 2 * r ^ 3) :=
        div_square_le_div_cube_mul_y (by norm_num) (by positivity) hr hrR
  let a := numeratorY3 x y / (q : ℂ)
  let b := (3 : ℂ) * numeratorY2 x y * (lambdaD1 y : ℂ) / (q : ℂ) ^ 2
  let d := (3 : ℂ) * numeratorY1 x y * (lambdaD2 y : ℂ) / (q : ℂ) ^ 2
  let e := (6 : ℂ) * numeratorY1 x y * (lambdaD1 y : ℂ) ^ 2 / (q : ℂ) ^ 3
  let f := massiveNumerator x y * (lambdaD3 y : ℂ) / (q : ℂ) ^ 2
  let g := (6 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) *
    (lambdaD2 y : ℂ) / (q : ℂ) ^ 3
  let j := (6 : ℂ) * massiveNumerator x y * (lambdaD1 y : ℂ) ^ 3 / (q : ℂ) ^ 4
  have htri : ‖a - b - d + e - f + g - j‖ ≤
      ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ := by
    have hj := norm_sub_le (a - b - d + e - f + g) j
    have hg := norm_add_le (a - b - d + e - f) g
    have hf := norm_sub_le (a - b - d + e) f
    have he := norm_add_le (a - b - d) e
    have hd := norm_sub_le (a - b) d
    have hb := norm_sub_le a b
    linarith
  change ‖a - b - d + e - f + g - j‖ ≤
    (2 * R ^ 2 * c⁻¹ + (14 * R + 12) * c⁻¹ ^ 2 +
      72 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ := htri
    _ ≤ (2 * r) / (c * r ^ 2) +
        (3 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (r ^ 2 * 2) / (c * r ^ 2) ^ 2 +
        (6 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 3) / (c * r ^ 2) ^ 4 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h1 h2) h3) h4) h5) h6) h7
    _ ≤ (2 * R ^ 2) / (c * r ^ 3) +
        (12 * R) / (c ^ 2 * r ^ 3) +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (2 * R) / (c ^ 2 * r ^ 3) +
        (6 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 3) / (c * r ^ 2) ^ 4 := by
      linarith
    _ = (2 * R ^ 2 * c⁻¹ + (14 * R + 12) * c⁻¹ ^ 2 +
      72 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3 := by
      field_simp <;> ring

/-- The zeroth through third pure-`y` derivative estimates, stated for Lean's
`iteratedDeriv` of the actual first-family symbol. -/
theorem norm_iteratedDeriv_firstMassiveSymbol_y {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstMassiveSymbol μ x t) y‖ ≤
        (4 / Real.pi ^ 2)⁻¹ ∧
    ‖iteratedDeriv 1 (fun t => firstMassiveSymbol μ x t) y‖ ≤
        (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstMassiveSymbol μ x t) y‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
          10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 + 8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) /
          frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstMassiveSymbol μ x t) y‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) ^ 2 * (4 / Real.pi ^ 2)⁻¹ +
          (14 * (Real.sqrt 2 * Real.pi) + 12) * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
          frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstMassiveSymbol_y,
    iteratedDeriv_one_firstMassiveSymbol_y hμ,
    iteratedDeriv_two_firstMassiveSymbol_y hμ,
    iteratedDeriv_three_firstMassiveSymbol_y hμ]
  exact ⟨norm_firstMassiveSymbol_le hμ hx hy hxy,
    norm_firstMassiveSymbolY1_le hμ hx hy hxy,
    norm_firstMassiveSymbolY2_le hμ hx hy hxy,
    norm_firstMassiveSymbolY3_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
