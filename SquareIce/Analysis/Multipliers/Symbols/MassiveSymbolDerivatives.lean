import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import SquareIce.Components.Radius.Transverse

/-!
# Derivatives of an actual massive resolvent symbol

This file treats the first component `b A₁ / (μ + Λ)` in
`eq:massive.multiplier.symbols` of Nguyen's `main.tex` (lines 1708--1716),
with `b(θ) = exp(i θ₁) - 1`.  The complex symbol is not replaced by a real
surrogate.  We compute its first three iterated derivatives in `θ₁` and prove
the corresponding Mikhlin bounds on the fundamental square.

The remaining mixed partials, the second resolvent symbol, Mikhlin's theorem,
and transference are outside this file's claim.
-/

open scoped BigOperators Topology Real
open Filter Set

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse

/-- The Euclidean frequency radius, used for the paper's `|θ|`. -/
def frequencyRadius (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- The exact gradient symbol, written with cosines. -/
def massiveLambda (x y : ℝ) : ℝ :=
  4 - 2 * Real.cos x - 2 * Real.cos y

lemma massiveLambda_eq_complexGradientSymbol (x y : ℝ) :
    massiveLambda x y = complexGradientSymbol x y := by
  unfold massiveLambda complexGradientSymbol
  rw [normSq_unitExp_sub_one, normSq_unitExp_sub_one]
  have hx := cos_eq_one_sub_two_sin_sq x
  have hy := cos_eq_one_sub_two_sin_sq y
  linarith

lemma massiveLambda_nonneg (x y : ℝ) : 0 ≤ massiveLambda x y := by
  rw [massiveLambda_eq_complexGradientSymbol]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- One component of the symbol of `𝐃`. -/
noncomputable def gradientComponent (x : ℝ) : ℂ := unitExp x - 1

/-- The numerator `b A₁` in the first family in
`eq:massive.multiplier.symbols`. -/
noncomputable def massiveNumerator (x y : ℝ) : ℂ :=
  gradientComponent x * Transverse.A1 x y

/-- The positive resolvent denominator. -/
def massiveDenominator (μ x y : ℝ) : ℝ := μ + massiveLambda x y

/-- An actual complex component in `eq:massive.multiplier.symbols`. -/
noncomputable def firstMassiveSymbol (μ x y : ℝ) : ℂ :=
  massiveNumerator x y / (massiveDenominator μ x y : ℂ)

/-- Direct identification with the paper's `b A₁ / (μ + Λ)`, taking
`b(θ) = exp(i θ₁) - 1` and `i = 1`. -/
theorem firstMassiveSymbol_eq_paper (μ x y : ℝ) :
    firstMassiveSymbol μ x y =
      (unitExp x - 1) * Transverse.A1 x y /
        ((μ + complexGradientSymbol x y : ℝ) : ℂ) := by
  rw [firstMassiveSymbol, massiveNumerator, gradientComponent, massiveDenominator,
    massiveLambda_eq_complexGradientSymbol]

lemma frequencyRadius_nonneg (x y : ℝ) : 0 ≤ frequencyRadius x y :=
  Real.sqrt_nonneg _

lemma frequencyRadius_sq (x y : ℝ) :
    frequencyRadius x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))

lemma frequencyRadius_pos {x y : ℝ} (hxy : (x, y) ≠ 0) :
    0 < frequencyRadius x y := by
  rw [frequencyRadius, Real.sqrt_pos]
  have h : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hxy
    exact Prod.ext hn.1 hn.2
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg y]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg x]

lemma abs_le_frequencyRadius_left (x y : ℝ) : |x| ≤ frequencyRadius x y := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg y]

lemma abs_le_frequencyRadius_right (x y : ℝ) : |y| ≤ frequencyRadius x y := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg x]

lemma frequencyRadius_le_sqrt_two_mul_pi {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    frequencyRadius x y ≤ Real.sqrt 2 * Real.pi := by
  have hs := frequencyRadius_sq x y
  have hx2 : x ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [sq_abs x, abs_nonneg x, Real.pi_pos]
  have hy2 : y ^ 2 ≤ Real.pi ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y, Real.pi_pos]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR : 0 ≤ Real.sqrt 2 * Real.pi := mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  nlinarith [Real.pi_pos]

/-- Jordan's inequality in the normalization of `lem:mult`. -/
lemma massiveLambda_lower {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * frequencyRadius x y ^ 2 ≤ massiveLambda x y := by
  have hx' := Real.cos_le_one_sub_mul_cos_sq hx
  have hy' := Real.cos_le_one_sub_mul_cos_sq hy
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hxterm : (4 / Real.pi ^ 2) * x ^ 2 ≤ 2 - 2 * Real.cos x := by
    calc
      (4 / Real.pi ^ 2) * x ^ 2 = 2 * (2 / Real.pi ^ 2 * x ^ 2) := by ring
      _ ≤ 2 * (1 - Real.cos x) := by linarith
      _ = 2 - 2 * Real.cos x := by ring
  have hyterm : (4 / Real.pi ^ 2) * y ^ 2 ≤ 2 - 2 * Real.cos y := by
    calc
      (4 / Real.pi ^ 2) * y ^ 2 = 2 * (2 / Real.pi ^ 2 * y ^ 2) := by ring
      _ ≤ 2 * (1 - Real.cos y) := by linarith
      _ = 2 - 2 * Real.cos y := by ring
  rw [frequencyRadius_sq]
  unfold massiveLambda
  nlinarith

lemma massiveDenominator_pos {μ x y : ℝ} (hμ : 0 < μ) :
    0 < massiveDenominator μ x y := by
  unfold massiveDenominator
  linarith [massiveLambda_nonneg x y]

lemma hasDerivAt_unitExp (x : ℝ) :
    HasDerivAt unitExp (unitExp x * Complex.I) x := by
  unfold unitExp
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I x := by
    simpa using (hasDerivAt_id x).ofReal_comp.mul_const Complex.I
  simpa [mul_comm] using h.cexp

lemma norm_unitExp (x : ℝ) : ‖unitExp x‖ = 1 := by
  simpa [unitExp] using Complex.norm_exp_ofReal_mul_I x

lemma norm_unitExp_sub_one_le (x : ℝ) : ‖unitExp x - 1‖ ≤ |x| := by
  rw [Complex.norm_def, normSq_unitExp_sub_one]
  have hs : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq
  calc
    Real.sqrt (4 * Real.sin (x / 2) ^ 2) ≤ Real.sqrt (x ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    _ = |x| := Real.sqrt_sq_eq_abs x

lemma norm_unitExp_add_one_le (x : ℝ) : ‖unitExp x + 1‖ ≤ 2 := by
  calc
    ‖unitExp x + 1‖ ≤ ‖unitExp x‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = 2 := by rw [norm_unitExp, norm_one]; norm_num

/-- Closed forms for the first three numerator derivatives. -/
noncomputable def numeratorD1 (x y : ℝ) : ℂ :=
  2 * Complex.I * (unitExp x) ^ 2 * (unitExp y - 1)

noncomputable def numeratorD2 (x y : ℝ) : ℂ :=
  -4 * (unitExp x) ^ 2 * (unitExp y - 1)

noncomputable def numeratorD3 (x y : ℝ) : ℂ :=
  -8 * Complex.I * (unitExp x) ^ 2 * (unitExp y - 1)

/-- The denominator derivatives in the first coordinate. -/
def lambdaD1 (x : ℝ) : ℝ := 2 * Real.sin x

def lambdaD2 (x : ℝ) : ℝ := 2 * Real.cos x

def lambdaD3 (x : ℝ) : ℝ := -2 * Real.sin x

lemma hasDerivAt_massiveNumerator (x y : ℝ) :
    HasDerivAt (fun t => massiveNumerator t y) (numeratorD1 x y) x := by
  have hb := (hasDerivAt_unitExp x).sub_const 1
  have hA := ((hasDerivAt_unitExp x).add_const 1).const_mul (unitExp y - 1)
  convert hb.mul hA using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [numeratorD1]
    ring


lemma hasDerivAt_numeratorD1 (x y : ℝ) :
    HasDerivAt (fun t => numeratorD1 t y) (numeratorD2 x y) x := by
  have h := (((hasDerivAt_unitExp x).pow 2).const_mul
    (2 * Complex.I)).mul_const (unitExp y - 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [numeratorD2, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring_nf
    simp [Complex.I_sq]
    ring


lemma hasDerivAt_numeratorD2 (x y : ℝ) :
    HasDerivAt (fun t => numeratorD2 t y) (numeratorD3 x y) x := by
  have h := (((hasDerivAt_unitExp x).pow 2).const_mul (-4 : ℂ)).mul_const
    (unitExp y - 1)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [numeratorD3, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring


lemma hasDerivAt_massiveDenominator (μ x y : ℝ) :
    HasDerivAt (fun t => massiveDenominator μ t y) (lambdaD1 x) x := by
  have h := (hasDerivAt_const x (μ + 4 - 2 * Real.cos y)).sub
    ((Real.hasDerivAt_cos x).const_mul (2 : ℝ))
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [massiveDenominator, massiveLambda, Pi.sub_apply]
    ring
  case e'_9 =>
    simp only [lambdaD1]
    ring

lemma hasDerivAt_lambdaD1 (x : ℝ) :
    HasDerivAt lambdaD1 (lambdaD2 x) x := by
  change HasDerivAt (fun t : ℝ => 2 * Real.sin t) (2 * Real.cos x) x
  exact (Real.hasDerivAt_sin x).const_mul (2 : ℝ)

lemma hasDerivAt_lambdaD2 (x : ℝ) :
    HasDerivAt lambdaD2 (lambdaD3 x) x := by
  have h := (Real.hasDerivAt_cos x).const_mul (2 : ℝ)
  convert h using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [lambdaD3]
    ring


/-- First three exact derivatives of the resolvent quotient. -/
noncomputable def firstMassiveSymbolD1 (μ x y : ℝ) : ℂ :=
  numeratorD1 x y / (massiveDenominator μ x y : ℂ) -
    massiveNumerator x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2

noncomputable def firstMassiveSymbolD2 (μ x y : ℝ) : ℂ :=
  numeratorD2 x y / (massiveDenominator μ x y : ℂ) -
    2 * numeratorD1 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    massiveNumerator x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    2 * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3

noncomputable def firstMassiveSymbolD3 (μ x y : ℝ) : ℂ :=
  numeratorD3 x y / (massiveDenominator μ x y : ℂ) -
    3 * numeratorD2 x y * (lambdaD1 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 -
    3 * numeratorD1 x y * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * numeratorD1 x y * (lambdaD1 x : ℂ) ^ 2 /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    massiveNumerator x y * (lambdaD3 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 2 +
    6 * massiveNumerator x y * (lambdaD1 x : ℂ) * (lambdaD2 x : ℂ) /
      (massiveDenominator μ x y : ℂ) ^ 3 -
    6 * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 3 /
      (massiveDenominator μ x y : ℂ) ^ 4

lemma hasDerivAt_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbol μ t y)
      (firstMassiveSymbolD1 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  convert (hasDerivAt_massiveNumerator x y).div hQ hQ0 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstMassiveSymbolD1]
    field_simp [hQ0]


lemma hasDerivAt_firstMassiveSymbolD1 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolD1 μ t y)
      (firstMassiveSymbolD2 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  have hN1 := (hasDerivAt_numeratorD1 x y).div hQ hQ0
  have hNL := ((hasDerivAt_massiveNumerator x y).mul
    (hasDerivAt_lambdaD1 x).ofReal_comp).div (hQ.pow 2) (pow_ne_zero 2 hQ0)
  convert hN1.sub hNL using 1
  all_goals try { with_unfolding_all rfl }
  case e'_9 =>
    simp only [firstMassiveSymbolD2, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0]
    ring


lemma hasDerivAt_firstMassiveSymbolD2 {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    HasDerivAt (fun t => firstMassiveSymbolD2 μ t y)
      (firstMassiveSymbolD3 μ x y) x := by
  have hQ := (hasDerivAt_massiveDenominator μ x y).ofReal_comp
  have hQ0 : (massiveDenominator μ x y : ℂ) ≠ 0 := by
    exact_mod_cast (massiveDenominator_pos (μ := μ) (x := x) (y := y) hμ).ne'
  have hL1 := (hasDerivAt_lambdaD1 x).ofReal_comp
  have hL2 := (hasDerivAt_lambdaD2 x).ofReal_comp
  have hT1 := (hasDerivAt_numeratorD2 x y).div hQ hQ0
  have hT2 := (((hasDerivAt_numeratorD1 x y).mul hL1).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)).const_mul (2 : ℂ)
  have hT3 := ((hasDerivAt_massiveNumerator x y).mul hL2).div
    (hQ.pow 2) (pow_ne_zero 2 hQ0)
  have hT4 := (((hasDerivAt_massiveNumerator x y).mul (hL1.pow 2)).div
    (hQ.pow 3) (pow_ne_zero 3 hQ0)).const_mul (2 : ℂ)
  convert (hT1.sub hT2).sub hT3 |>.add hT4 using 1
  all_goals try { with_unfolding_all rfl }
  case e'_8 =>
    funext t
    simp only [firstMassiveSymbolD2, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.pow_apply]
    ring
  case e'_9 =>
    simp only [firstMassiveSymbolD3, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hQ0]
    ring

lemma iteratedDeriv_zero_firstMassiveSymbol (μ y : ℝ) :
    iteratedDeriv 0 (fun x => firstMassiveSymbol μ x y) =
      fun x => firstMassiveSymbol μ x y := by
  exact iteratedDeriv_zero

lemma iteratedDeriv_one_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 1 (fun x => firstMassiveSymbol μ x y) =
      fun x => firstMassiveSymbolD1 μ x y := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_firstMassiveSymbol hμ x y).deriv

lemma iteratedDeriv_two_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 2 (fun x => firstMassiveSymbol μ x y) =
      fun x => firstMassiveSymbolD2 μ x y := by
  rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one_firstMassiveSymbol hμ]
  funext x
  exact (hasDerivAt_firstMassiveSymbolD1 hμ x y).deriv

lemma iteratedDeriv_three_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    iteratedDeriv 3 (fun x => firstMassiveSymbol μ x y) =
      fun x => firstMassiveSymbolD3 μ x y := by
  rw [show 3 = 2 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_two_firstMassiveSymbol hμ]
  funext x
  exact (hasDerivAt_firstMassiveSymbolD2 hμ x y).deriv


/-! ## Norm bounds -/

lemma norm_massiveNumerator_le (x y : ℝ) :
    ‖massiveNumerator x y‖ ≤ 2 * |x| * |y| := by
  rw [massiveNumerator, gradientComponent, Transverse.A1, norm_mul, norm_mul]
  have hx := norm_unitExp_sub_one_le x
  have hy := norm_unitExp_sub_one_le y
  have hpx := norm_unitExp_add_one_le x
  have hyprod : ‖unitExp y - 1‖ * ‖unitExp x + 1‖ ≤ |y| * 2 :=
    mul_le_mul hy hpx (norm_nonneg _) (abs_nonneg y)
  calc
    ‖unitExp x - 1‖ * (‖unitExp y - 1‖ * ‖unitExp x + 1‖) ≤ |x| * (|y| * 2) :=
      mul_le_mul hx hyprod (by positivity) (abs_nonneg x)
    _ = 2 * |x| * |y| := by ring

lemma norm_massiveNumerator_le_radius_sq (x y : ℝ) :
    ‖massiveNumerator x y‖ ≤ frequencyRadius x y ^ 2 := by
  have h := norm_massiveNumerator_le x y
  rw [frequencyRadius_sq]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

lemma norm_numeratorD1_le_radius (x y : ℝ) :
    ‖numeratorD1 x y‖ ≤ 2 * frequencyRadius x y := by
  have hy := (norm_unitExp_sub_one_le y).trans (abs_le_frequencyRadius_right x y)
  calc
    ‖numeratorD1 x y‖ = 2 * ‖unitExp y - 1‖ := by
      simp [numeratorD1, norm_pow, norm_unitExp]
    _ ≤ 2 * frequencyRadius x y := by linarith

lemma norm_numeratorD2_le {y : ℝ} (x : ℝ) (hy : |y| ≤ Real.pi) :
    ‖numeratorD2 x y‖ ≤ 4 * Real.pi := by
  have hy' := norm_unitExp_sub_one_le y
  calc
    ‖numeratorD2 x y‖ = 4 * ‖unitExp y - 1‖ := by
      simp [numeratorD2, norm_pow, norm_unitExp]
    _ ≤ 4 * Real.pi := by linarith

lemma norm_numeratorD3_le {y : ℝ} (x : ℝ) (hy : |y| ≤ Real.pi) :
    ‖numeratorD3 x y‖ ≤ 8 * Real.pi := by
  have hy' := norm_unitExp_sub_one_le y
  calc
    ‖numeratorD3 x y‖ = 8 * ‖unitExp y - 1‖ := by
      simp [numeratorD3, norm_pow, norm_unitExp]
    _ ≤ 8 * Real.pi := by linarith

lemma abs_lambdaD1_le_radius (x y : ℝ) :
    |lambdaD1 x| ≤ 2 * frequencyRadius x y := by
  calc
    |lambdaD1 x| = 2 * |Real.sin x| := by simp [lambdaD1, abs_mul]
    _ ≤ 2 * |x| := by linarith [Real.abs_sin_le_abs (x := x)]
    _ ≤ 2 * frequencyRadius x y := by
      linarith [abs_le_frequencyRadius_left x y]

lemma abs_lambdaD2_le (x : ℝ) : |lambdaD2 x| ≤ 2 := by
  rw [lambdaD2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [Real.abs_cos_le_one x]

lemma abs_lambdaD3_le (x : ℝ) : |lambdaD3 x| ≤ 2 := by
  have h := Real.sin_le_one x
  have h' := Real.neg_one_le_sin x
  have hs : |Real.sin x| ≤ 1 := abs_le.2 ⟨h', h⟩
  rw [lambdaD3, abs_mul]
  norm_num
  exact hs

/-- Move a real denominator power below `q ≥ c r²` to the comparison
power `(c r²)^k`.  This is the only inverse inequality needed below. -/
private lemma norm_div_real_pow_le {z : ℂ} {A q c r : ℝ}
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

private lemma div_square_le_div_cube_mul {A c r R : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r) (hrR : r ≤ R) :
    A / (c * r ^ 2) ≤ A * R / (c * r ^ 3) := by
  have h2 : 0 < c * r ^ 2 := by positivity
  have h3 : 0 < c * r ^ 3 := by positivity
  rw [div_le_div_iff₀ h2 h3]
  calc
    A * (c * r ^ 3) = (A * r) * (c * r ^ 2) := by ring
    _ ≤ (A * R) * (c * r ^ 2) := by gcongr
    _ = A * R * (c * r ^ 2) := by ring

/-- Zeroth-order Mikhlin bound, uniformly in `μ > 0`. -/
theorem norm_firstMassiveSymbol_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
        (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbol μ x y‖ ≤ (4 / Real.pi ^ 2)⁻¹ := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith
  have hN : ‖massiveNumerator x y‖ ≤ r ^ 2 := norm_massiveNumerator_le_radius_sq x y
  have h := norm_div_real_pow_le (z := massiveNumerator x y) hN hc hr hq 1
  change ‖massiveNumerator x y / (q : ℂ)‖ ≤ c⁻¹
  calc
    _ ≤ r ^ 2 / (c * r ^ 2) := by simpa only [pow_one] using h
    _ = c⁻¹ := by field_simp

/-- First-order Mikhlin bound, uniformly in `μ > 0`. -/
theorem norm_firstMassiveSymbolD1_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolD1 μ x y‖ ≤
      (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
        frequencyRadius x y := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hL1 := abs_lambdaD1_le_radius x y
  have hNL : ‖massiveNumerator x y * (lambdaD1 x : ℂ)‖ ≤ r ^ 2 * (2 * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hN hL1 (abs_nonneg _) (by positivity)
  have h1 : ‖numeratorD1 x y / (q : ℂ)‖ ≤ (2 * r) / (c * r ^ 2) := by
    simpa only [pow_one] using norm_div_real_pow_le hN1 hc hr hq 1
  have h2 := norm_div_real_pow_le hNL hc hr hq 2
  change ‖numeratorD1 x y / (q : ℂ) -
    massiveNumerator x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2‖ ≤
      (2 * c⁻¹ + 2 * c⁻¹ ^ 2) / r
  calc
    _ ≤ ‖numeratorD1 x y / (q : ℂ)‖ +
        ‖massiveNumerator x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2‖ := norm_sub_le _ _
    _ ≤ (2 * r) / (c * r ^ 2) + (r ^ 2 * (2 * r)) / (c * r ^ 2) ^ 2 :=
      add_le_add h1 h2
    _ = (2 * c⁻¹ + 2 * c⁻¹ ^ 2) / r := by field_simp


/-- Second-order Mikhlin bound for the same actual symbol. -/
theorem norm_firstMassiveSymbolD2_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolD2 μ x y‖ ≤
      (4 * Real.pi * (4 / Real.pi ^ 2)⁻¹ + 10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
        8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 := by
  let r := frequencyRadius x y
  let c : ℝ := 4 / Real.pi ^ 2
  let q := massiveDenominator μ x y
  have hr : 0 < r := frequencyRadius_pos hxy
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hN2 := norm_numeratorD2_le x hy
  have hL1 := abs_lambdaD1_le_radius x y
  have hL2 := abs_lambdaD2_le x
  have h2N1L : ‖(2 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ)‖ ≤
      2 * (2 * r) * (2 * r) := by
    calc
      _ = 2 * ‖numeratorD1 x y‖ * |lambdaD1 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL2 : ‖massiveNumerator x y * (lambdaD2 x : ℂ)‖ ≤ r ^ 2 * 2 := by
    calc
      _ = ‖massiveNumerator x y‖ * |lambdaD2 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h2NLsq : ‖(2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      2 * r ^ 2 * (2 * r) ^ 2 := by
    calc
      _ = 2 * ‖massiveNumerator x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 : ‖numeratorD2 x y / (q : ℂ)‖ ≤ (4 * Real.pi) / (c * r ^ 2) := by
    simpa only [pow_one] using norm_div_real_pow_le hN2 hc hr hq 1
  have h2 := norm_div_real_pow_le h2N1L hc hr hq 2
  have h3 := norm_div_real_pow_le hNL2 hc hr hq 2
  have h4 := norm_div_real_pow_le h2NLsq hc hr hq 3
  let a := numeratorD2 x y / (q : ℂ)
  let b := (2 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let d := massiveNumerator x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let e := (2 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 2 / (q : ℂ) ^ 3
  have htri : ‖a - b - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := by
    have hadd := norm_add_le (a - b - d) e
    have hsub2 := norm_sub_le (a - b) d
    have hsub1 := norm_sub_le a b
    linarith
  change ‖a - b - d + e‖ ≤
    (4 * Real.pi * c⁻¹ + 10 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ := htri
    _ ≤ (4 * Real.pi) / (c * r ^ 2) +
        (2 * (2 * r) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (r ^ 2 * 2) / (c * r ^ 2) ^ 2 +
        (2 * r ^ 2 * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 := by
      exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (4 * Real.pi * c⁻¹ + 10 * c⁻¹ ^ 2 + 8 * c⁻¹ ^ 3) / r ^ 2 := by
      field_simp
      ring


set_option maxHeartbeats 800000 in
/-- Third-order Mikhlin bound for the first `θ₁` partial, uniformly in mass. -/
theorem norm_firstMassiveSymbolD3_le {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖firstMassiveSymbolD3 μ x y‖ ≤
      (8 * Real.pi * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
        (24 * Real.pi + 12 + 2 * (Real.sqrt 2 * Real.pi)) *
          (4 / Real.pi ^ 2)⁻¹ ^ 2 +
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
  have hL := massiveLambda_lower hx hy
  have hq : c * r ^ 2 ≤ q := by
    dsimp [q, c, r]
    unfold massiveDenominator
    linarith
  have hN := norm_massiveNumerator_le_radius_sq x y
  have hN1 := norm_numeratorD1_le_radius x y
  have hN2 := norm_numeratorD2_le x hy
  have hN3 := norm_numeratorD3_le x hy
  have hL1 := abs_lambdaD1_le_radius x y
  have hL2 := abs_lambdaD2_le x
  have hL3 := abs_lambdaD3_le x
  have h3N2L : ‖(3 : ℂ) * numeratorD2 x y * (lambdaD1 x : ℂ)‖ ≤
      3 * (4 * Real.pi) * (2 * r) := by
    calc
      _ = 3 * ‖numeratorD2 x y‖ * |lambdaD1 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h3N1L2 : ‖(3 : ℂ) * numeratorD1 x y * (lambdaD2 x : ℂ)‖ ≤
      3 * (2 * r) * 2 := by
    calc
      _ = 3 * ‖numeratorD1 x y‖ * |lambdaD2 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6N1Lsq : ‖(6 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ) ^ 2‖ ≤
      6 * (2 * r) * (2 * r) ^ 2 := by
    calc
      _ = 6 * ‖numeratorD1 x y‖ * |lambdaD1 x| ^ 2 := by
        simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have hNL3 : ‖massiveNumerator x y * (lambdaD3 x : ℂ)‖ ≤ r ^ 2 * 2 := by
    calc
      _ = ‖massiveNumerator x y‖ * |lambdaD3 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NL1L2 : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
      (lambdaD2 x : ℂ)‖ ≤ 6 * r ^ 2 * (2 * r) * 2 := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 x| * |lambdaD2 x| := by
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h6NLcube : ‖(6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 3‖ ≤
      6 * r ^ 2 * (2 * r) ^ 3 := by
    calc
      _ = 6 * ‖massiveNumerator x y‖ * |lambdaD1 x| ^ 3 := by
        simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by gcongr
  have h1 : ‖numeratorD3 x y / (q : ℂ)‖ ≤ (8 * Real.pi) / (c * r ^ 2) := by
    simpa only [pow_one] using norm_div_real_pow_le hN3 hc hr hq 1
  have h2 := norm_div_real_pow_le h3N2L hc hr hq 2
  have h3 := norm_div_real_pow_le h3N1L2 hc hr hq 2
  have h4 := norm_div_real_pow_le h6N1Lsq hc hr hq 3
  have h5 := norm_div_real_pow_le hNL3 hc hr hq 2
  have h6 := norm_div_real_pow_le h6NL1L2 hc hr hq 3
  have h7 := norm_div_real_pow_le h6NLcube hc hr hq 4
  have hb1 : (8 * Real.pi) / (c * r ^ 2) ≤
      (8 * Real.pi * R) / (c * r ^ 3) := by
    exact div_square_le_div_cube_mul (by positivity) hc hr hrR
  have hb5 : (r ^ 2 * 2) / (c * r ^ 2) ^ 2 ≤ (2 * R) / (c ^ 2 * r ^ 3) := by
    calc
      (r ^ 2 * 2) / (c * r ^ 2) ^ 2 = 2 / (c ^ 2 * r ^ 2) := by field_simp
      _ ≤ 2 * R / (c ^ 2 * r ^ 3) :=
        div_square_le_div_cube_mul (by norm_num) (by positivity) hr hrR
  let a := numeratorD3 x y / (q : ℂ)
  let b := (3 : ℂ) * numeratorD2 x y * (lambdaD1 x : ℂ) / (q : ℂ) ^ 2
  let d := (3 : ℂ) * numeratorD1 x y * (lambdaD2 x : ℂ) / (q : ℂ) ^ 2
  let e := (6 : ℂ) * numeratorD1 x y * (lambdaD1 x : ℂ) ^ 2 / (q : ℂ) ^ 3
  let f := massiveNumerator x y * (lambdaD3 x : ℂ) / (q : ℂ) ^ 2
  let g := (6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) *
    (lambdaD2 x : ℂ) / (q : ℂ) ^ 3
  let j := (6 : ℂ) * massiveNumerator x y * (lambdaD1 x : ℂ) ^ 3 / (q : ℂ) ^ 4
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
    (8 * Real.pi * R * c⁻¹ + (24 * Real.pi + 12 + 2 * R) * c⁻¹ ^ 2 +
      72 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3
  calc
    _ ≤ ‖a‖ + ‖b‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖j‖ := htri
    _ ≤ (8 * Real.pi) / (c * r ^ 2) +
        (3 * (4 * Real.pi) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (r ^ 2 * 2) / (c * r ^ 2) ^ 2 +
        (6 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 3) / (c * r ^ 2) ^ 4 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add h1 h2) h3) h4) h5) h6) h7
    _ ≤ (8 * Real.pi * R) / (c * r ^ 3) +
        (3 * (4 * Real.pi) * (2 * r)) / (c * r ^ 2) ^ 2 +
        (3 * (2 * r) * 2) / (c * r ^ 2) ^ 2 +
        (6 * (2 * r) * (2 * r) ^ 2) / (c * r ^ 2) ^ 3 +
        (2 * R) / (c ^ 2 * r ^ 3) +
        (6 * r ^ 2 * (2 * r) * 2) / (c * r ^ 2) ^ 3 +
        (6 * r ^ 2 * (2 * r) ^ 3) / (c * r ^ 2) ^ 4 := by
      linarith
    _ = (8 * Real.pi * R * c⁻¹ + (24 * Real.pi + 12 + 2 * R) * c⁻¹ ^ 2 +
      72 * c⁻¹ ^ 3 + 48 * c⁻¹ ^ 4) / r ^ 3 := by
      field_simp
      ring


/-- The zeroth through third `θ₁` derivative estimates, stated directly for
Lean's `iteratedDeriv` of the paper symbol. -/
theorem norm_iteratedDeriv_firstMassiveSymbol {μ : ℝ} (hμ : 0 < μ) {x y : ℝ}
    (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) (hxy : (x, y) ≠ 0) :
    ‖iteratedDeriv 0 (fun t => firstMassiveSymbol μ t y) x‖ ≤
        (4 / Real.pi ^ 2)⁻¹ ∧
    ‖iteratedDeriv 1 (fun t => firstMassiveSymbol μ t y) x‖ ≤
        (2 * (4 / Real.pi ^ 2)⁻¹ + 2 * (4 / Real.pi ^ 2)⁻¹ ^ 2) /
          frequencyRadius x y ∧
    ‖iteratedDeriv 2 (fun t => firstMassiveSymbol μ t y) x‖ ≤
        (4 * Real.pi * (4 / Real.pi ^ 2)⁻¹ + 10 * (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          8 * (4 / Real.pi ^ 2)⁻¹ ^ 3) / frequencyRadius x y ^ 2 ∧
    ‖iteratedDeriv 3 (fun t => firstMassiveSymbol μ t y) x‖ ≤
        (8 * Real.pi * (Real.sqrt 2 * Real.pi) * (4 / Real.pi ^ 2)⁻¹ +
          (24 * Real.pi + 12 + 2 * (Real.sqrt 2 * Real.pi)) *
            (4 / Real.pi ^ 2)⁻¹ ^ 2 +
          72 * (4 / Real.pi ^ 2)⁻¹ ^ 3 + 48 * (4 / Real.pi ^ 2)⁻¹ ^ 4) /
          frequencyRadius x y ^ 3 := by
  rw [iteratedDeriv_zero_firstMassiveSymbol, iteratedDeriv_one_firstMassiveSymbol hμ,
    iteratedDeriv_two_firstMassiveSymbol hμ, iteratedDeriv_three_firstMassiveSymbol hμ]
  exact ⟨norm_firstMassiveSymbol_le hμ hx hy hxy,
    norm_firstMassiveSymbolD1_le hμ hx hy hxy,
    norm_firstMassiveSymbolD2_le hμ hx hy hxy,
    norm_firstMassiveSymbolD3_le hμ hx hy hxy⟩

end
end MassiveMultiplier
end SquareIce
