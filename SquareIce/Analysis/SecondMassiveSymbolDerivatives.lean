import SquareIce.Analysis.MassiveSymbolDerivatives

/-!
# The second family of massive resolvent symbols

This file treats `sqrt(mu) * A_i / (mu + Lambda)` from
`eq:massive.multiplier.symbols` of Nguyen's `main.tex`.  The mass factor is
constant in the frequency variables.  We prove exact quotient derivatives and
mass-uniform Mikhlin bounds for the first three derivatives in the first
coordinate.  The quotient argument is stated for an arbitrary numerator and
its specified derivatives, and is instantiated separately to the literal
complex symbols `A1` and `A2` from `eq:transverse.symbols`.

No discrete Mikhlin theorem, transference result, periodic extension, mixed
partial derivative, or main theorem is claimed here.
-/

open scoped BigOperators Topology Real
open Filter MeasureTheory Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- A numerator in the second massive family, with its explicit mass factor. -/
noncomputable def secondSymbolOf (N : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * N x y / (massiveDenominator μ x y : ℂ)

/-- First quotient derivative, with every mass factor kept explicit. -/
noncomputable def secondSymbolOfD1 (N N1 : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * N1 x y / (massiveDenominator μ x y : ℂ) -
    (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2

/-- Second quotient derivative, with every mass factor kept explicit. -/
noncomputable def secondSymbolOfD2 (N N1 N2 : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * N2 x y / (massiveDenominator μ x y : ℂ) -
    2 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    (Real.sqrt μ : ℂ) * N x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3

/-- Third quotient derivative, with every mass factor kept explicit. -/
noncomputable def secondSymbolOfD3 (N N1 N2 N3 : ℝ → ℝ → ℂ) (μ x y : ℝ) : ℂ :=
  (Real.sqrt μ : ℂ) * N3 x y / (massiveDenominator μ x y : ℂ) -
    3 * (Real.sqrt μ : ℂ) * N2 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    3 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    (Real.sqrt μ : ℂ) * N x y * (lambdaD3 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) *
      (lambdaD2 x : ℂ) / (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 3 /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_secondSymbolOf {N N1 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) (hN : HasDerivAt (fun t => N t y) (N1 x y) x) :
    HasDerivAt (fun t => secondSymbolOf N μ t y)
      (secondSymbolOfD1 N N1 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  convert (hN.div hQ hQ0).const_mul (Real.sqrt μ : ℂ) using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOf, Pi.div_apply]
    ring
  · simp only [secondSymbolOfD1]
    field_simp [hQ0] <;> ring

lemma hasDerivAt_secondSymbolOfD1 {N N1 N2 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (x y : ℝ) (hN : HasDerivAt (fun t => N t y) (N1 x y) x)
    (hN1 : HasDerivAt (fun t => N1 t y) (N2 x y) x) :
    HasDerivAt (fun t => secondSymbolOfD1 N N1 μ t y)
      (secondSymbolOfD2 N N1 N2 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  have hT1 := (hN1.div hQ hQ0).const_mul (Real.sqrt μ : ℂ)
  have hT2 := (((hN.mul (hasDerivAt_lambdaD1 x).ofReal_comp).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (Real.sqrt μ : ℂ))
  convert hT1.sub hT2 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOfD1, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
      Pi.pow_apply]
    ring
  · simp only [secondSymbolOfD2, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0] <;> ring

lemma hasDerivAt_secondSymbolOfD2 {N N1 N2 N3 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (x y : ℝ)
    (hN : HasDerivAt (fun t => N t y) (N1 x y) x)
    (hN1 : HasDerivAt (fun t => N1 t y) (N2 x y) x)
    (hN2 : HasDerivAt (fun t => N2 t y) (N3 x y) x) :
    HasDerivAt (fun t => secondSymbolOfD2 N N1 N2 μ t y)
      (secondSymbolOfD3 N N1 N2 N3 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  have hL1 := (hasDerivAt_lambdaD1 x).ofReal_comp
  have hL2 := (hasDerivAt_lambdaD2 x).ofReal_comp
  let s : ℂ := Real.sqrt μ
  have hT1 := (hN2.div hQ hQ0).const_mul s
  have hT2 := (((hN1.mul hL1).div (hQ.pow 2)
    (pow_ne_zero 2 hQ0)).const_mul s).const_mul (2 : ℂ)
  have hT3 := (((hN.mul hL2).div (hQ.pow 2)
    (pow_ne_zero 2 hQ0)).const_mul s)
  have hT4 := ((((hN.mul (hL1.pow 2)).div (hQ.pow 3)
    (pow_ne_zero 3 hQ0)).const_mul s).const_mul (2 : ℂ))
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  · funext t
    simp only [secondSymbolOfD2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]
    dsimp [s]
    ring
  · simp only [secondSymbolOfD3, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    dsimp [s]
    field_simp [hQ0] <;> ring

lemma iteratedDeriv_zero_secondSymbolOf (N : ℝ → ℝ → ℂ) (μ y : ℝ) :
    iteratedDeriv 0 (fun x => secondSymbolOf N μ x y) =
      fun x => secondSymbolOf N μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_secondSymbolOf {N N1 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (hN : ∀ x y, HasDerivAt (fun t => N t y) (N1 x y) x) (y : ℝ) :
    iteratedDeriv 1 (fun x => secondSymbolOf N μ x y) =
      fun x => secondSymbolOfD1 N N1 μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_secondSymbolOf hμ x y (hN x y)).deriv

lemma iteratedDeriv_two_secondSymbolOf {N N1 N2 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (hN : ∀ x y, HasDerivAt (fun t => N t y) (N1 x y) x)
    (hN1 : ∀ x y, HasDerivAt (fun t => N1 t y) (N2 x y) x) (y : ℝ) :
    iteratedDeriv 2 (fun x => secondSymbolOf N μ x y) =
      fun x => secondSymbolOfD2 N N1 N2 μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_secondSymbolOf hμ hN]
  funext x
  exact (hasDerivAt_secondSymbolOfD1 hμ x y (hN x y) (hN1 x y)).deriv

lemma iteratedDeriv_three_secondSymbolOf {N N1 N2 N3 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) (hN : ∀ x y, HasDerivAt (fun t => N t y) (N1 x y) x)
    (hN1 : ∀ x y, HasDerivAt (fun t => N1 t y) (N2 x y) x)
    (hN2 : ∀ x y, HasDerivAt (fun t => N2 t y) (N3 x y) x) (y : ℝ) :
    iteratedDeriv 3 (fun x => secondSymbolOf N μ x y) =
      fun x => secondSymbolOfD3 N N1 N2 N3 μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_secondSymbolOf hμ hN hN1]
  funext x
  exact (hasDerivAt_secondSymbolOfD2 hμ x y (hN x y) (hN1 x y) (hN2 x y)).deriv

/-- One inverse denominator factor absorbs just half of the mass factor.
The remaining integer powers are estimated by `q >= c*r^2`. -/
private lemma norm_sqrt_mul_div_pow_succ_le {z : ℂ} {A μ q c r : ℝ}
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

end
end MassiveMultiplier
end SquareIce


namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

namespace SecondFamily

/-- Zeroth-order estimate for any numerator bounded by `2*r`. -/
theorem norm_secondSymbolOf_le {N : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) :
    ‖secondSymbolOf N μ x y‖ ≤ 2 / Real.sqrt (4 / Real.pi ^ 2) := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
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
  have h0 := norm_sqrt_mul_div_pow_succ_le (z := N x y) (A := 2 * r)
    hμ.le hN hc hr hμq hq 0
  have h0' : ‖(Real.sqrt μ : ℂ) * N x y / (q : ℂ)‖ ≤
      (2 * r) / Real.sqrt (c * r ^ 2) := by
    simpa only [Nat.zero_add, pow_zero, div_one, pow_one] using h0
  change ‖(Real.sqrt μ : ℂ) * N x y / (q : ℂ)‖ ≤ 2 / Real.sqrt c
  calc
    _ ≤ (2 * r) / Real.sqrt (c * r ^ 2) := h0'
    _ = 2 / Real.sqrt c := by
      rw [hsqrtB]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hc), ne_of_gt hr]

/-- First-order estimate.  The mass factor is not estimated away until after
one square root of the denominator has been allocated to it. -/
theorem norm_secondSymbolOfD1_le {N N1 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) (hN1 : ‖N1 x y‖ ≤ 2) :
    ‖secondSymbolOfD1 N N1 μ x y‖ ≤
      (2 / Real.sqrt (4 / Real.pi ^ 2) +
        4 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2))) /
        frequencyRadius x y := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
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
  have hL1 := abs_lambdaD1_le_radius x y
  have hNL : ‖N x y * (lambdaD1 x : ℂ)‖ ≤ (2 * r) * (2 * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hN hL1 (abs_nonneg _) (by positivity)
  have h1 := norm_sqrt_mul_div_pow_succ_le (z := N1 x y) (A := 2)
    hμ.le hN1 hc hr hμq hq 0
  have h2 := norm_sqrt_mul_div_pow_succ_le (z := N x y * (lambdaD1 x : ℂ))
    (A := (2 * r) * (2 * r)) hμ.le hNL hc hr hμq hq 1
  have h1' : ‖(Real.sqrt μ : ℂ) * N1 x y / (q : ℂ)‖ ≤
      2 / Real.sqrt (c * r ^ 2) := by
    simpa only [Nat.zero_add, pow_zero, div_one, pow_one] using h1
  have h2' : ‖(Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2‖ ≤
      (((2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [Nat.reduceAdd, pow_one, mul_assoc] using h2
  change ‖(Real.sqrt μ : ℂ) * N1 x y / (q : ℂ) -
    (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2‖ ≤
      (2 / Real.sqrt c + 4 / (Real.sqrt c * c)) / r
  calc
    _ ≤ ‖(Real.sqrt μ : ℂ) * N1 x y / (q : ℂ)‖ +
        ‖(Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2‖ :=
      norm_sub_le _ _
    _ ≤ 2 / Real.sqrt (c * r ^ 2) +
        (((2 * r) * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) :=
      add_le_add h1' h2'
    _ = (2 / Real.sqrt c + 4 / (Real.sqrt c * c)) / r := by
      rw [hsqrtB]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hc), ne_of_gt hc, ne_of_gt hr]
      <;> ring

/-- Second-order estimate, with `R = sqrt(2)*pi` used only to put the first
term in the common `r^(-2)` form. -/
theorem norm_secondSymbolOfD2_le {N N1 N2 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) (hN1 : ‖N1 x y‖ ≤ 2)
    (hN2 : ‖N2 x y‖ ≤ 2) :
    ‖secondSymbolOfD2 N N1 N2 μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
        12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
        16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)) /
        frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let R := Real.sqrt 2 * Real.pi
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have hrR : r ≤ R := frequencyRadius_le_sqrt_two_mul_pi hx hy
  have hc : 0 < c := by dsimp [c]; positivity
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
  have hL1 := abs_lambdaD1_le_radius x y
  have hL2 := abs_lambdaD2_le x
  have h2N1L : ‖(2 : ℂ) * N1 x y * (lambdaD1 x : ℂ)‖ ≤ 2 * 2 * (2 * r) := by
    calc
      _ = 2 * ‖N1 x y‖ * |lambdaD1 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL2 : ‖N x y * (lambdaD2 x : ℂ)‖ ≤ (2 * r) * 2 := by
    calc
      _ = ‖N x y‖ * |lambdaD2 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NLsq : ‖(2 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      2 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖N x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 := norm_sqrt_mul_div_pow_succ_le (z := N2 x y) (A := 2)
    hμ.le hN2 hc hr hμq hq 0
  have h2 := norm_sqrt_mul_div_pow_succ_le
    (z := (2 : ℂ) * N1 x y * (lambdaD1 x : ℂ)) (A := 2 * 2 * (2 * r))
    hμ.le h2N1L hc hr hμq hq 1
  have h3 := norm_sqrt_mul_div_pow_succ_le (z := N x y * (lambdaD2 x : ℂ))
    (A := (2 * r) * 2) hμ.le hNL2 hc hr hμq hq 1
  have h4 := norm_sqrt_mul_div_pow_succ_le
    (z := (2 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2)
    (A := 2 * (2 * r) * (2 * r) ^ 2) hμ.le h2NLsq hc hr hμq hq 2
  let a := (Real.sqrt μ : ℂ) * N2 x y / (q : ℂ)
  let b := 2 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let d := (Real.sqrt μ : ℂ) * N x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let e := 2 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 2 / (q : ℂ) ^ 3
  have ha : ‖a‖ ≤ 2 / Real.sqrt (c * r ^ 2) := by
    simpa only [a, Nat.zero_add, pow_zero, div_one, pow_one] using h1
  have hb : ‖b‖ ≤ ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [b, Nat.reduceAdd, pow_one, mul_assoc, mul_left_comm, mul_comm] using h2
  have hd : ‖d‖ ≤ (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [d, Nat.reduceAdd, pow_one, mul_assoc] using h3
  have he : ‖e‖ ≤ ((2 * (2 * r) * (2 * r) ^ 2) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [e, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h4
  have htri : ‖a - b - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
    have hadd := norm_add_le (a - b - d) e
    have hsub2 := norm_sub_le (a - b) d
    have hsub1 := norm_sub_le a b
    linarith
  have hb1 : 2 / Real.sqrt (c * r ^ 2) ≤ (2 * R) / (Real.sqrt c * r ^ 2) := by
    rw [hsqrtB]
    calc
      2 / (Real.sqrt c * r) = (2 * r) / (Real.sqrt c * r ^ 2) := by
        field_simp [ne_of_gt (Real.sqrt_pos.2 hc), ne_of_gt hr]
        <;> ring
      _ ≤ (2 * R) / (Real.sqrt c * r ^ 2) := by gcongr
  change ‖a - b - d + e‖ ≤
    (2 * R / Real.sqrt c + 12 / (Real.sqrt c * c) +
      16 / (Real.sqrt c * c ^ 2)) / r ^ 2
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := htri
    _ ≤ 2 / Real.sqrt (c * r ^ 2) +
        ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 := by
      exact add_le_add (add_le_add (add_le_add ha hb) hd) he
    _ ≤ (2 * R) / (Real.sqrt c * r ^ 2) +
        ((2 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((2 * (2 * r) * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 2 := by linarith
    _ = (2 * R / Real.sqrt c + 12 / (Real.sqrt c * c) +
        16 / (Real.sqrt c * c ^ 2)) / r ^ 2 := by
      rw [hsqrtB]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hc), ne_of_gt hc, ne_of_gt hr]
      <;> ring

set_option maxHeartbeats 800000 in
/-- Third-order estimate for the second-family quotient. -/
theorem norm_secondSymbolOfD3_le {N N1 N2 N3 : ℝ → ℝ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) (hN1 : ‖N1 x y‖ ≤ 2)
    (hN2 : ‖N2 x y‖ ≤ 2) (hN3 : ‖N3 x y‖ ≤ 2) :
    ‖secondSymbolOfD3 N N1 N2 N3 μ x y‖ ≤
      (2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
        16 * (Real.sqrt 2 * Real.pi) /
          (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
        12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
        96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
        96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)) /
        frequencyRadius x y ^ 3 := by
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
  have hL1 := abs_lambdaD1_le_radius x y
  have hL2 := abs_lambdaD2_le x
  have hL3 := abs_lambdaD3_le x
  have h3N2L : ‖(3 : ℂ) * N2 x y * (lambdaD1 x : ℂ)‖ ≤ 3 * 2 * (2 * r) := by
    calc
      _ = 3 * ‖N2 x y‖ * |lambdaD1 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h3N1L2 : ‖(3 : ℂ) * N1 x y * (lambdaD2 x : ℂ)‖ ≤ 3 * 2 * 2 := by
    calc
      _ = 3 * ‖N1 x y‖ * |lambdaD2 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6N1Lsq : ‖(6 : ℂ) * N1 x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      6 * 2 * (2 * r) ^ 2 := by
    calc
      _ = 6 * ‖N1 x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL3 : ‖N x y * (lambdaD3 x : ℂ)‖ ≤ (2 * r) * 2 := by
    calc
      _ = ‖N x y‖ * |lambdaD3 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NL1L2 : ‖(6 : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD2 x : ℂ)‖ ≤
      6 * (2 * r) * (2 * r) * 2 := by
    calc
      _ = 6 * ‖N x y‖ * |lambdaD1 x| * |lambdaD2 x| := by
        simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLcube : ‖(6 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 3‖ ≤
      6 * (2 * r) * (2 * r) ^ 3 := by
    calc
      _ = 6 * ‖N x y‖ * |lambdaD1 x| ^ 3 := by
        simp [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 := norm_sqrt_mul_div_pow_succ_le (z := N3 x y) (A := 2)
    hμ.le hN3 hc hr hμq hq 0
  have h2 := norm_sqrt_mul_div_pow_succ_le
    (z := (3 : ℂ) * N2 x y * (lambdaD1 x : ℂ)) (A := 3 * 2 * (2 * r))
    hμ.le h3N2L hc hr hμq hq 1
  have h3 := norm_sqrt_mul_div_pow_succ_le
    (z := (3 : ℂ) * N1 x y * (lambdaD2 x : ℂ)) (A := 3 * 2 * 2)
    hμ.le h3N1L2 hc hr hμq hq 1
  have h4 := norm_sqrt_mul_div_pow_succ_le
    (z := (6 : ℂ) * N1 x y * (lambdaD1 x : ℂ) ^ 2) (A := 6 * 2 * (2 * r) ^ 2)
    hμ.le h6N1Lsq hc hr hμq hq 2
  have h5 := norm_sqrt_mul_div_pow_succ_le (z := N x y * (lambdaD3 x : ℂ))
    (A := (2 * r) * 2) hμ.le hNL3 hc hr hμq hq 1
  have h6 := norm_sqrt_mul_div_pow_succ_le
    (z := (6 : ℂ) * N x y * (lambdaD1 x : ℂ) * (lambdaD2 x : ℂ))
    (A := 6 * (2 * r) * (2 * r) * 2) hμ.le h6NL1L2 hc hr hμq hq 2
  have h7 := norm_sqrt_mul_div_pow_succ_le
    (z := (6 : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 3)
    (A := 6 * (2 * r) * (2 * r) ^ 3) hμ.le h6NLcube hc hr hμq hq 3
  let a := (Real.sqrt μ : ℂ) * N3 x y / (q : ℂ)
  let b := 3 * (Real.sqrt μ : ℂ) * N2 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let d := 3 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let e := 6 * (Real.sqrt μ : ℂ) * N1 x y * (lambdaD1 x : ℂ) ^ 2 / (q : ℂ) ^ 3
  let f := (Real.sqrt μ : ℂ) * N x y * (lambdaD3 x : ℂ) / (q : ℂ) ^ 2
  let g := 6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) *
    (lambdaD2 x : ℂ) / (q : ℂ) ^ 3
  let j := 6 * (Real.sqrt μ : ℂ) * N x y * (lambdaD1 x : ℂ) ^ 3 / (q : ℂ) ^ 4
  have ha : ‖a‖ ≤ 2 / Real.sqrt (c * r ^ 2) := by
    simpa only [a, Nat.zero_add, pow_zero, div_one, pow_one] using h1
  have hb : ‖b‖ ≤ ((3 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [b, Nat.reduceAdd, pow_one, mul_assoc, mul_left_comm, mul_comm] using h2
  have hd : ‖d‖ ≤ ((3 * 2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [d, Nat.reduceAdd, pow_one, mul_assoc, mul_left_comm, mul_comm] using h3
  have he : ‖e‖ ≤ ((6 * 2 * (2 * r) ^ 2) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [e, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h4
  have hf : ‖f‖ ≤ (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) := by
    simpa only [f, Nat.reduceAdd, pow_one, mul_assoc] using h5
  have hg : ‖g‖ ≤ ((6 * (2 * r) * (2 * r) * 2) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 := by
    simpa only [g, show 2 + 1 = 3 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h6
  have hj : ‖j‖ ≤ ((6 * (2 * r) * (2 * r) ^ 3) /
      Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 3 := by
    simpa only [j, show 3 + 1 = 4 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h7
  have htri : ‖a - b - d + e - f + g - j‖ ≤
      ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ := by
    have hj' := norm_sub_le (a - b - d + e - f + g) j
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
        field_simp [ne_of_gt hsc, ne_of_gt hr]
        <;> ring
      _ ≤ (2 * R ^ 2) / (Real.sqrt c * r ^ 3) := by gcongr
  have hbb : ((3 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ≤
      (12 * R) / (Real.sqrt c * c * r ^ 3) := by
    rw [hsqrtB]
    calc
      ((3 * 2 * (2 * r)) / (Real.sqrt c * r)) / (c * r ^ 2) =
          12 / (Real.sqrt c * c * r ^ 2) := by
        field_simp [ne_of_gt hsc, ne_of_gt hc, ne_of_gt hr]
        <;> ring
      _ = (12 * r) / (Real.sqrt c * c * r ^ 3) := by
        field_simp [ne_of_gt hsc, ne_of_gt hc, ne_of_gt hr]
        <;> ring
      _ ≤ (12 * R) / (Real.sqrt c * c * r ^ 3) := by gcongr
  have hbf : (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ≤
      (4 * R) / (Real.sqrt c * c * r ^ 3) := by
    rw [hsqrtB]
    calc
      (((2 * r) * 2) / (Real.sqrt c * r)) / (c * r ^ 2) =
          4 / (Real.sqrt c * c * r ^ 2) := by
        field_simp [ne_of_gt hsc, ne_of_gt hc, ne_of_gt hr]
        <;> ring
      _ = (4 * r) / (Real.sqrt c * c * r ^ 3) := by
        field_simp [ne_of_gt hsc, ne_of_gt hc, ne_of_gt hr]
        <;> ring
      _ ≤ (4 * R) / (Real.sqrt c * c * r ^ 3) := by gcongr
  change ‖a - b - d + e - f + g - j‖ ≤
    (2 * R ^ 2 / Real.sqrt c + 16 * R / (Real.sqrt c * c) +
      12 / (Real.sqrt c * c) + 96 / (Real.sqrt c * c ^ 2) +
      96 / (Real.sqrt c * c ^ 3)) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ := htri
    _ ≤ 2 / Real.sqrt (c * r ^ 2) +
        ((3 * 2 * (2 * r)) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((3 * 2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((6 * 2 * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 +
        (((2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((6 * (2 * r) * (2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 +
        ((6 * (2 * r) * (2 * r) ^ 3) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add ha hb) hd) he) hf) hg) hj
    _ ≤ (2 * R ^ 2) / (Real.sqrt c * r ^ 3) +
        (12 * R) / (Real.sqrt c * c * r ^ 3) +
        ((3 * 2 * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) +
        ((6 * 2 * (2 * r) ^ 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 +
        (4 * R) / (Real.sqrt c * c * r ^ 3) +
        ((6 * (2 * r) * (2 * r) * 2) / Real.sqrt (c * r ^ 2)) / (c * r ^ 2) ^ 2 +
        ((6 * (2 * r) * (2 * r) ^ 3) / Real.sqrt (c * r ^ 2)) /
          (c * r ^ 2) ^ 3 := by linarith
    _ = (2 * R ^ 2 / Real.sqrt c + 16 * R / (Real.sqrt c * c) +
        12 / (Real.sqrt c * c) + 96 / (Real.sqrt c * c ^ 2) +
        96 / (Real.sqrt c * c ^ 3)) / r ^ 3 := by
      rw [hsqrtB]
      field_simp [ne_of_gt hsc, ne_of_gt hc, ne_of_gt hr]
      <;> ring

/-- All four pure first-coordinate estimates for `iteratedDeriv`. -/
theorem norm_iteratedDeriv_secondSymbolOf {N N1 N2 N3 : ℝ → ℝ → ℂ} {μ : ℝ}
    (hμ : 0 < μ) {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hxy : (x, y) ≠ 0)
    (hdN : ∀ u v, HasDerivAt (fun t => N t v) (N1 u v) u)
    (hdN1 : ∀ u v, HasDerivAt (fun t => N1 t v) (N2 u v) u)
    (hdN2 : ∀ u v, HasDerivAt (fun t => N2 t v) (N3 u v) u)
    (hN : ‖N x y‖ ≤ 2 * frequencyRadius x y) (hN1 : ‖N1 x y‖ ≤ 2)
    (hN2 : ‖N2 x y‖ ≤ 2) (hN3 : ‖N3 x y‖ ≤ 2) :
    ‖iteratedDeriv 0 (fun t => secondSymbolOf N μ t y) x‖ ≤
        2 / Real.sqrt (4 / Real.pi ^ 2) ∧
    ‖iteratedDeriv 1 (fun t => secondSymbolOf N μ t y) x‖ ≤
        (2 / Real.sqrt (4 / Real.pi ^ 2) +
          4 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2))) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => secondSymbolOf N μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)) /
          frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => secondSymbolOf N μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
          16 * (Real.sqrt 2 * Real.pi) /
            (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)) /
          frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_secondSymbolOf, iteratedDeriv_one_secondSymbolOf hμ hdN,
    iteratedDeriv_two_secondSymbolOf hμ hdN hdN1,
    iteratedDeriv_three_secondSymbolOf hμ hdN hdN1 hdN2]
  exact ⟨norm_secondSymbolOf_le hμ hx hy hxy hN,
    norm_secondSymbolOfD1_le hμ hx hy hxy hN hN1,
    norm_secondSymbolOfD2_le hμ hx hy hxy hN hN1 hN2,
    norm_secondSymbolOfD3_le hμ hx hy hxy hN hN1 hN2 hN3⟩

end SecondFamily

/-! ## Literal first and second components from `eq:transverse.symbols` -/

noncomputable def secondNumerator1D1 (x y : ℝ) : ℂ :=
  (unitExp y - 1) * (unitExp x * Complex.I)

noncomputable def secondNumerator1D2 (x y : ℝ) : ℂ :=
  -(unitExp y - 1) * unitExp x

noncomputable def secondNumerator1D3 (x y : ℝ) : ℂ :=
  -(unitExp y - 1) * (unitExp x * Complex.I)

noncomputable def secondNumerator2D1 (x y : ℝ) : ℂ :=
  -(unitExp x * Complex.I) * (unitExp y + 1)

noncomputable def secondNumerator2D2 (x y : ℝ) : ℂ :=
  unitExp x * (unitExp y + 1)

noncomputable def secondNumerator2D3 (x y : ℝ) : ℂ :=
  (unitExp x * Complex.I) * (unitExp y + 1)

lemma hasDerivAt_secondNumerator1 (x y : ℝ) :
    HasDerivAt (fun t => Transverse.A1 t y) (secondNumerator1D1 x y) x := by
  have h := ((hasDerivAt_unitExp x).add_const 1).const_mul (unitExp y - 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator1D1 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1D1 t y) (secondNumerator1D2 x y) x := by
  have h := ((hasDerivAt_unitExp x).mul_const Complex.I).const_mul (unitExp y - 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [secondNumerator1D1, secondNumerator1D2]
    ring_nf
    simp [Complex.I_sq]

lemma hasDerivAt_secondNumerator1D2 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator1D2 t y) (secondNumerator1D3 x y) x := by
  have h := (hasDerivAt_unitExp x).const_mul (-(unitExp y - 1))
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2 (x y : ℝ) :
    HasDerivAt (fun t => Transverse.A2 t y) (secondNumerator2D1 x y) x := by
  have h := (((hasDerivAt_unitExp x).sub_const 1).neg).mul_const (unitExp y + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma hasDerivAt_secondNumerator2D1 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2D1 t y) (secondNumerator2D2 x y) x := by
  have h := (((hasDerivAt_unitExp x).mul_const Complex.I).neg).mul_const (unitExp y + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [secondNumerator2D1, secondNumerator2D2]
    ring_nf
    simp [Complex.I_sq]
    ring

lemma hasDerivAt_secondNumerator2D2 (x y : ℝ) :
    HasDerivAt (fun t => secondNumerator2D2 t y) (secondNumerator2D3 x y) x := by
  have h := (hasDerivAt_unitExp x).mul_const (unitExp y + 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }

lemma norm_unitExp_sub_one_le_two (x : ℝ) : ‖unitExp x - 1‖ ≤ 2 := by
  calc
    ‖unitExp x - 1‖ ≤ ‖unitExp x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_unitExp, norm_one]; norm_num

lemma norm_A1_le_two_mul_radius (x y : ℝ) :
    ‖Transverse.A1 x y‖ ≤ 2 * frequencyRadius x y := by
  rw [Transverse.A1, norm_mul]
  calc
    ‖unitExp y - 1‖ * ‖unitExp x + 1‖ ≤ |y| * 2 :=
      mul_le_mul (norm_unitExp_sub_one_le y) (norm_unitExp_add_one_le x)
        (norm_nonneg _) (abs_nonneg y)
    _ ≤ 2 * frequencyRadius x y := by
      linarith [abs_le_frequencyRadius_right x y]

lemma norm_A2_le_two_mul_radius (x y : ℝ) :
    ‖Transverse.A2 x y‖ ≤ 2 * frequencyRadius x y := by
  rw [Transverse.A2, norm_mul, norm_neg]
  calc
    ‖unitExp x - 1‖ * ‖unitExp y + 1‖ ≤ |x| * 2 :=
      mul_le_mul (norm_unitExp_sub_one_le x) (norm_unitExp_add_one_le y)
        (norm_nonneg _) (abs_nonneg x)
    _ ≤ 2 * frequencyRadius x y := by
      linarith [abs_le_frequencyRadius_left x y]

lemma norm_secondNumerator1D1_le (x y : ℝ) : ‖secondNumerator1D1 x y‖ ≤ 2 := by
  simpa [secondNumerator1D1, norm_mul, norm_unitExp] using norm_unitExp_sub_one_le_two y

lemma norm_secondNumerator1D2_le (x y : ℝ) : ‖secondNumerator1D2 x y‖ ≤ 2 := by
  simpa only [secondNumerator1D2, norm_mul, norm_neg, norm_unitExp, mul_one] using
    norm_unitExp_sub_one_le_two y

lemma norm_secondNumerator1D3_le (x y : ℝ) : ‖secondNumerator1D3 x y‖ ≤ 2 := by
  simpa only [secondNumerator1D3, norm_mul, norm_neg, norm_unitExp, Complex.norm_I,
    mul_one] using norm_unitExp_sub_one_le_two y

lemma norm_secondNumerator2D1_le (x y : ℝ) : ‖secondNumerator2D1 x y‖ ≤ 2 := by
  simpa [secondNumerator2D1, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

lemma norm_secondNumerator2D2_le (x y : ℝ) : ‖secondNumerator2D2 x y‖ ≤ 2 := by
  simpa [secondNumerator2D2, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

lemma norm_secondNumerator2D3_le (x y : ℝ) : ‖secondNumerator2D3 x y‖ ≤ 2 := by
  simpa [secondNumerator2D3, norm_mul, norm_unitExp] using norm_unitExp_add_one_le y

/-- The actual second-family component for `i=1`. -/
noncomputable def secondMassiveSymbol1 (μ x y : ℝ) : ℂ := secondSymbolOf Transverse.A1 μ x y

/-- The actual second-family component for `i=2`. -/
noncomputable def secondMassiveSymbol2 (μ x y : ℝ) : ℂ := secondSymbolOf Transverse.A2 μ x y

theorem secondMassiveSymbol1_eq_paper (μ x y : ℝ) :
    secondMassiveSymbol1 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A1 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [secondMassiveSymbol1, secondSymbolOf, massiveDenominator,
    massiveLambda_eq_complexGradientSymbol]

theorem secondMassiveSymbol2_eq_paper (μ x y : ℝ) :
    secondMassiveSymbol2 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A2 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [secondMassiveSymbol2, secondSymbolOf, massiveDenominator,
    massiveLambda_eq_complexGradientSymbol]

/-- The second-family estimates for the literal `A1`, uniformly in `mu>0`. -/
theorem norm_iteratedDeriv_secondMassiveSymbol1 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => secondMassiveSymbol1 μ t y) x‖ ≤
        2 / Real.sqrt (4 / Real.pi ^ 2) ∧
    ‖iteratedDeriv 1 (fun t => secondMassiveSymbol1 μ t y) x‖ ≤
        (2 / Real.sqrt (4 / Real.pi ^ 2) +
          4 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2))) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => secondMassiveSymbol1 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)) /
          frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => secondMassiveSymbol1 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
          16 * (Real.sqrt 2 * Real.pi) /
            (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)) /
          frequencyRadius x y ^ 3 := by
  unfold secondMassiveSymbol1
  exact SecondFamily.norm_iteratedDeriv_secondSymbolOf hμ hx hy hxy
    hasDerivAt_secondNumerator1 hasDerivAt_secondNumerator1D1
    hasDerivAt_secondNumerator1D2 (norm_A1_le_two_mul_radius x y)
    (norm_secondNumerator1D1_le x y) (norm_secondNumerator1D2_le x y)
    (norm_secondNumerator1D3_le x y)

/-- The same estimates for the literal `A2`, including its source sign. -/
theorem norm_iteratedDeriv_secondMassiveSymbol2 {μ : ℝ} (hμ : 0 < μ)
    {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => secondMassiveSymbol2 μ t y) x‖ ≤
        2 / Real.sqrt (4 / Real.pi ^ 2) ∧
    ‖iteratedDeriv 1 (fun t => secondMassiveSymbol2 μ t y) x‖ ≤
        (2 / Real.sqrt (4 / Real.pi ^ 2) +
          4 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2))) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => secondMassiveSymbol2 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) / Real.sqrt (4 / Real.pi ^ 2) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          16 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2)) /
          frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => secondMassiveSymbol2 μ t y) x‖ ≤
        (2 * (Real.sqrt 2 * Real.pi) ^ 2 / Real.sqrt (4 / Real.pi ^ 2) +
          16 * (Real.sqrt 2 * Real.pi) /
            (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          12 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2)) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 2) +
          96 / (Real.sqrt (4 / Real.pi ^ 2) * (4 / Real.pi ^ 2) ^ 3)) /
          frequencyRadius x y ^ 3 := by
  unfold secondMassiveSymbol2
  exact SecondFamily.norm_iteratedDeriv_secondSymbolOf hμ hx hy hxy
    hasDerivAt_secondNumerator2 hasDerivAt_secondNumerator2D1
    hasDerivAt_secondNumerator2D2 (norm_A2_le_two_mul_radius x y)
    (norm_secondNumerator2D1_le x y) (norm_secondNumerator2D2_le x y)
    (norm_secondNumerator2D3_le x y)

end
end MassiveMultiplier
end SquareIce
