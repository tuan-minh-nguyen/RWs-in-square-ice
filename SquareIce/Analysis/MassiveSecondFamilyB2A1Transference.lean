import SquareIce.Analysis.MassiveB1A2Transference
import SquareIce.Analysis.FirstFamilyB2A1
import SquareIce.Analysis.SecondMassiveSymbolHigherMixedBounds

/-!
# All-`Lp` transfer for the literal second-family and `b₂A₁` massive symbols

This module completes, for the two symbol families that were still open, the
same regular positive-mass route that `MassiveB1A2Transference` established for
literal `b₁A₂`:

* `√μ · A₁/(μ+Λ)` and `√μ · A₂/(μ+Λ)` (the second family of
  `eq:massive.multiplier.symbols`, i.e. the `μ^{1/2} A_i/(μ+Λ)` multiplier of
  `eq:mul2`), and
* literal `b₂A₁/(μ+Λ)` of `eq:massive.multiplier.symbols`.

For each of them we prove, with no symbol replaced by a surrogate:

1. the exact identification with the paper's formula in period-one Fourier
   coordinates (`θ = 2πx`), on the same `2π`-scaled coordinates used by the
   accepted `periodicB1A2`;
2. separate one-periodicity in each coordinate, for every `μ`;
3. joint `C^∞` smoothness for `μ > 0`;
4. the exact Fourier-coefficient/kernel correspondence between the periodic
   symbol and the matrix coefficients of the multiplier (`periodicKernel2`
   versus `UnitAddTorus.mFourierCoeff`), including the `2π` normalization and
   the character sign;
5. unconditional `ℓ¹` summability of that kernel for every `μ > 0`;
6. the genuine all-`Lp` transference bound on the actual checkerboard
   phase-augmented stationary model, and the exact convergent convolution
   series, with the constant equal to the literal `ℓ¹` norm of the kernel.

Two exact mass statements accompany the second family, and neither inserts a
mass-uniform constant:

* the kernel of `√μ A_i/(μ+Λ)` is exactly `√μ` times the kernel of
  `A_i/(μ+Λ)` (`periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul`), so the
  transference constant inherits exactly one factor `√μ`;
* the symbol itself is bounded *uniformly in `μ`*, by `π/2`
  (`norm_periodicSecondSymbol1_le`, `norm_periodicSecondSymbol2_le`).  This is
  the `L²`-level content of the mass scaling in `eq:mul2`: the `μ^{1/2}`
  multiplier is uniformly bounded, so `‖u_i‖₂ ≤ (π/2)‖ψ‖₂` with no mass loss.

What is *not* claimed: no discrete Mikhlin theorem, no singular
Calderón--Zygmund statement, and no mass-uniform bound on the `ℓ¹` norm of the
kernel, which is what a mass-uniform all-`Lp` constant in `eq:mul2` would
require.  The `ℓ¹` constant here is the exact one, finite for each `μ > 0`, and
its mass dependence is the explicit factor `√μ` above.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

set_option maxHeartbeats 800000

/-! ### The two symbols in period-one coordinates -/

/-- `A₁/(μ+Λ)` (no mass factor) in period-one Fourier coordinates. -/
def periodicA1OverDen (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
    (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ)

/-- `A₂/(μ+Λ)` (no mass factor) in period-one Fourier coordinates. -/
def periodicA2OverDen (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
    (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ)

/-- The literal `μ^{1/2} A₁/(μ+Λ)` multiplier of `eq:mul2` in period-one
Fourier coordinates. -/
def periodicSecondSymbol1 (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => secondMassiveSymbol1 μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- The literal `μ^{1/2} A₂/(μ+Λ)` multiplier of `eq:mul2` in period-one
Fourier coordinates. -/
def periodicSecondSymbol2 (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => secondMassiveSymbol2 μ (2 * Real.pi * x) (2 * Real.pi * y)

/-- Literal `b₂A₁/(μ+Λ)` in period-one Fourier coordinates. -/
def periodicB2A1 (μ : ℝ) : ℝ → ℝ → ℂ :=
  fun x y => firstFamilyB2A1 μ (2 * Real.pi * x) (2 * Real.pi * y)

/-! ### Exact identification with the paper -/

theorem periodicSecondSymbol1_eq_paper (μ x y : ℝ) :
    periodicSecondSymbol1 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
  unfold periodicSecondSymbol1
  exact secondMassiveSymbol1_eq_paper μ _ _

theorem periodicSecondSymbol2_eq_paper (μ x y : ℝ) :
    periodicSecondSymbol2 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
  unfold periodicSecondSymbol2
  exact secondMassiveSymbol2_eq_paper μ _ _

theorem periodicB2A1_eq_paper (μ x y : ℝ) :
    periodicB2A1 μ x y =
      (Transverse.unitExp (2 * Real.pi * y) - 1) *
          Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
  unfold periodicB2A1
  exact firstFamilyB2A1_eq_paper μ _ _

/-- The exact `√μ` factor separating the second family from the massless
normalization `A_i/(μ+Λ)`. -/
theorem periodicSecondSymbol1_eq_sqrt_mul (μ x y : ℝ) :
    periodicSecondSymbol1 μ x y =
      (Real.sqrt μ : ℂ) * periodicA1OverDen μ x y := by
  unfold periodicSecondSymbol1 periodicA1OverDen secondMassiveSymbol1 secondSymbolOf
  rw [mul_div_assoc]

theorem periodicSecondSymbol2_eq_sqrt_mul (μ x y : ℝ) :
    periodicSecondSymbol2 μ x y =
      (Real.sqrt μ : ℂ) * periodicA2OverDen μ x y := by
  unfold periodicSecondSymbol2 periodicA2OverDen secondMassiveSymbol2 secondSymbolOf
  rw [mul_div_assoc]

/-- Literal `b₂A₁` is the negative coordinate swap of the accepted literal
`b₁A₂`, at the level of the period-one symbols. -/
theorem periodicB2A1_eq_neg_swap (μ x y : ℝ) :
    periodicB2A1 μ x y = -periodicB1A2 μ y x := by
  unfold periodicB2A1 periodicB1A2
  exact firstFamilyB2A1_eq_neg_swap μ _ _

/-! ### Separate one-periodicity -/

lemma periodic_x_periodicA1OverDen (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicA1OverDen μ x y) 1 := by
  intro x
  show periodicA1OverDen μ (x + 1) y = periodicA1OverDen μ x y
  unfold periodicA1OverDen Transverse.A1 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_y_periodicA1OverDen (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicA1OverDen μ x) 1 := by
  intro y
  show periodicA1OverDen μ x (y + 1) = periodicA1OverDen μ x y
  unfold periodicA1OverDen Transverse.A1 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_x_periodicA2OverDen (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicA2OverDen μ x y) 1 := by
  intro x
  show periodicA2OverDen μ (x + 1) y = periodicA2OverDen μ x y
  unfold periodicA2OverDen Transverse.A2 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_y_periodicA2OverDen (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicA2OverDen μ x) 1 := by
  intro y
  show periodicA2OverDen μ x (y + 1) = periodicA2OverDen μ x y
  unfold periodicA2OverDen Transverse.A2 massiveDenominator massiveLambda
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring,
    unitExp_add_two_pi, Real.cos_add_two_pi]

lemma periodic_x_periodicSecondSymbol1 (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicSecondSymbol1 μ x y) 1 := by
  intro x
  show periodicSecondSymbol1 μ (x + 1) y = periodicSecondSymbol1 μ x y
  rw [periodicSecondSymbol1_eq_sqrt_mul, periodicSecondSymbol1_eq_sqrt_mul]
  exact congrArg (fun t => (Real.sqrt μ : ℂ) * t) (periodic_x_periodicA1OverDen μ y x)

lemma periodic_y_periodicSecondSymbol1 (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicSecondSymbol1 μ x) 1 := by
  intro y
  show periodicSecondSymbol1 μ x (y + 1) = periodicSecondSymbol1 μ x y
  rw [periodicSecondSymbol1_eq_sqrt_mul, periodicSecondSymbol1_eq_sqrt_mul]
  exact congrArg (fun t => (Real.sqrt μ : ℂ) * t) (periodic_y_periodicA1OverDen μ x y)

lemma periodic_x_periodicSecondSymbol2 (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicSecondSymbol2 μ x y) 1 := by
  intro x
  show periodicSecondSymbol2 μ (x + 1) y = periodicSecondSymbol2 μ x y
  rw [periodicSecondSymbol2_eq_sqrt_mul, periodicSecondSymbol2_eq_sqrt_mul]
  exact congrArg (fun t => (Real.sqrt μ : ℂ) * t) (periodic_x_periodicA2OverDen μ y x)

lemma periodic_y_periodicSecondSymbol2 (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicSecondSymbol2 μ x) 1 := by
  intro y
  show periodicSecondSymbol2 μ x (y + 1) = periodicSecondSymbol2 μ x y
  rw [periodicSecondSymbol2_eq_sqrt_mul, periodicSecondSymbol2_eq_sqrt_mul]
  exact congrArg (fun t => (Real.sqrt μ : ℂ) * t) (periodic_y_periodicA2OverDen μ x y)

lemma periodic_x_periodicB2A1 (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => periodicB2A1 μ x y) 1 := by
  intro x
  show periodicB2A1 μ (x + 1) y = periodicB2A1 μ x y
  rw [periodicB2A1_eq_neg_swap, periodicB2A1_eq_neg_swap]
  exact congrArg Neg.neg (periodic_y_periodicB1A2 μ y x)

lemma periodic_y_periodicB2A1 (μ : ℝ) (x : ℝ) :
    Function.Periodic (periodicB2A1 μ x) 1 := by
  intro y
  show periodicB2A1 μ x (y + 1) = periodicB2A1 μ x y
  rw [periodicB2A1_eq_neg_swap, periodicB2A1_eq_neg_swap]
  exact congrArg Neg.neg (periodic_x_periodicB1A2 μ x y)

/-! ### Joint smoothness of the `2π`-scaled denominator -/

lemma contDiff_periodicMassiveDenominator (μ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (massiveDenominator μ (2 * Real.pi * p.1) (2 * Real.pi * p.2) : ℂ)) := by
  have hcosx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.1)) :=
    Real.contDiff_cos.comp (by fun_prop)
  have hcosy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2)) :=
    Real.contDiff_cos.comp (by fun_prop)
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      massiveDenominator μ (2 * Real.pi * p.1) (2 * Real.pi * p.2)) := by
    unfold massiveDenominator massiveLambda
    exact contDiff_const.add ((contDiff_const.sub (contDiff_const.mul hcosx)).sub
      (contDiff_const.mul hcosy))
  exact Complex.ofRealCLM.contDiff.comp hden

/-! ### Joint smoothness of the symbols -/

lemma contDiff_periodicA1OverDen {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicA1OverDen μ)) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.1)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hexpy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.2)) :=
    contDiff_unitExp.comp (by fun_prop)
  unfold periodicA1OverDen Transverse.A1 Function.uncurry
  simp only [div_eq_mul_inv]
  apply ContDiff.mul
  · exact (hexpy.sub contDiff_const).mul (hexp.add contDiff_const)
  · apply ContDiff.inv
    · exact contDiff_periodicMassiveDenominator μ
    · intro p
      exact Complex.ofReal_ne_zero.mpr
        (massiveDenominator_pos (x := 2 * Real.pi * p.1)
          (y := 2 * Real.pi * p.2) hμ).ne'

lemma contDiff_periodicA2OverDen {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicA2OverDen μ)) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.1)) :=
    contDiff_unitExp.comp (by fun_prop)
  have hexpy : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Transverse.unitExp (2 * Real.pi * p.2)) :=
    contDiff_unitExp.comp (by fun_prop)
  unfold periodicA2OverDen Transverse.A2 Function.uncurry
  simp only [div_eq_mul_inv]
  apply ContDiff.mul
  · exact ((hexp.sub contDiff_const).neg).mul (hexpy.add contDiff_const)
  · apply ContDiff.inv
    · exact contDiff_periodicMassiveDenominator μ
    · intro p
      exact Complex.ofReal_ne_zero.mpr
        (massiveDenominator_pos (x := 2 * Real.pi * p.1)
          (y := 2 * Real.pi * p.2) hμ).ne'

lemma contDiff_periodicSecondSymbol1 {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicSecondSymbol1 μ)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (Real.sqrt μ : ℂ) * periodicA1OverDen μ p.1 p.2) :=
    contDiff_const.mul (contDiff_periodicA1OverDen (μ := μ) hμ)
  rw [show Function.uncurry (periodicSecondSymbol1 μ) =
      (fun p : ℝ × ℝ => periodicSecondSymbol1 μ p.1 p.2) from rfl]
  rw [show (fun p : ℝ × ℝ => periodicSecondSymbol1 μ p.1 p.2) =
      (fun p : ℝ × ℝ => (Real.sqrt μ : ℂ) * periodicA1OverDen μ p.1 p.2) from
    funext fun p => periodicSecondSymbol1_eq_sqrt_mul μ p.1 p.2]
  exact h

lemma contDiff_periodicSecondSymbol2 {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicSecondSymbol2 μ)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (Real.sqrt μ : ℂ) * periodicA2OverDen μ p.1 p.2) :=
    contDiff_const.mul (contDiff_periodicA2OverDen (μ := μ) hμ)
  rw [show Function.uncurry (periodicSecondSymbol2 μ) =
      (fun p : ℝ × ℝ => periodicSecondSymbol2 μ p.1 p.2) from rfl]
  rw [show (fun p : ℝ × ℝ => periodicSecondSymbol2 μ p.1 p.2) =
      (fun p : ℝ × ℝ => (Real.sqrt μ : ℂ) * periodicA2OverDen μ p.1 p.2) from
    funext fun p => periodicSecondSymbol2_eq_sqrt_mul μ p.1 p.2]
  exact h

lemma contDiff_periodicB2A1 {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (periodicB2A1 μ)) := by
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => periodicB1A2 μ p.2 p.1) := by
    have h := (contDiff_periodicB1A2 hμ).comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2, p.1)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  have hneg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => -periodicB1A2 μ p.2 p.1) := hswap.neg
  rw [show Function.uncurry (periodicB2A1 μ) =
      (fun p : ℝ × ℝ => periodicB2A1 μ p.1 p.2) from rfl]
  rw [show (fun p : ℝ × ℝ => periodicB2A1 μ p.1 p.2) =
      (fun p : ℝ × ℝ => -periodicB1A2 μ p.2 p.1) from
    funext fun p => periodicB2A1_eq_neg_swap μ p.1 p.2]
  exact hneg

/-! ### Exact Fourier-coefficient/kernel correspondence -/

/-- The matrix coefficients of the second-family multiplier, defined as the
literal torus Fourier coefficients of the periodic symbol. -/
def periodicSecondSymbol1Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (fun z : TwoTorus => periodicSecondSymbol1 μ (representative z 0) (representative z 1)) k

def periodicSecondSymbol2Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (fun z : TwoTorus => periodicSecondSymbol2 μ (representative z 0) (representative z 1)) k

def periodicB2A1Kernel (μ : ℝ) (k : TwoIndex) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (fun z : TwoTorus => periodicB2A1 μ (representative z 0) (representative z 1)) k

theorem periodicSecondSymbol1Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicSecondSymbol1Kernel μ k = periodicKernel2 (periodicSecondSymbol1 μ) k :=
  (periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicSecondSymbol1 hμ).continuous k).symm

theorem periodicSecondSymbol2Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicSecondSymbol2Kernel μ k = periodicKernel2 (periodicSecondSymbol2 μ) k :=
  (periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicSecondSymbol2 hμ).continuous k).symm

theorem periodicB2A1Kernel_eq_periodicKernel2 {μ : ℝ} (hμ : 0 < μ)
    (k : TwoIndex) :
    periodicB2A1Kernel μ k = periodicKernel2 (periodicB2A1 μ) k :=
  (periodicKernel2_eq_mFourierCoeff_lift
    (contDiff_periodicB2A1 hμ).continuous k).symm

/-! ### Unconditional `ℓ¹` summability -/

theorem summable_periodicKernel2_periodicSecondSymbol1 {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicSecondSymbol1 μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicSecondSymbol1 hμ)
    (periodic_x_periodicSecondSymbol1 μ) (periodic_y_periodicSecondSymbol1 μ)

theorem summable_periodicKernel2_periodicSecondSymbol2 {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicSecondSymbol2 μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicSecondSymbol2 hμ)
    (periodic_x_periodicSecondSymbol2 μ) (periodic_y_periodicSecondSymbol2 μ)

theorem summable_periodicKernel2_periodicB2A1 {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicB2A1 μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicB2A1 hμ)
    (periodic_x_periodicB2A1 μ) (periodic_y_periodicB2A1 μ)

theorem summable_periodicSecondSymbol1Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicSecondSymbol1Kernel μ) := by
  apply (summable_periodicKernel2_periodicSecondSymbol1 hμ).congr
  intro k
  exact (periodicSecondSymbol1Kernel_eq_periodicKernel2 hμ k).symm

theorem summable_periodicSecondSymbol2Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicSecondSymbol2Kernel μ) := by
  apply (summable_periodicKernel2_periodicSecondSymbol2 hμ).congr
  intro k
  exact (periodicSecondSymbol2Kernel_eq_periodicKernel2 hμ k).symm

theorem summable_periodicB2A1Kernel {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicB2A1Kernel μ) := by
  apply (summable_periodicKernel2_periodicB2A1 hμ).congr
  intro k
  exact (periodicB2A1Kernel_eq_periodicKernel2 hμ k).symm

/-! ### Exact `√μ` factorization of the second-family kernel -/

/-- Pulling a constant out of the two-dimensional period kernel. -/
theorem periodicKernel2_const_mul (c : ℂ) (m : ℝ → ℝ → ℂ) (k : TwoIndex) :
    periodicKernel2 (fun x y => c * m x y) k = c * periodicKernel2 m k := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  show (∫ y in (0 : ℝ)..1,
      periodicPhase (k 0) x * (periodicPhase (k 1) y * (c * m x y))) =
    c * ∫ y in (0 : ℝ)..1,
      periodicPhase (k 0) x * (periodicPhase (k 1) y * m x y)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  show periodicPhase (k 0) x * (periodicPhase (k 1) y * (c * m x y)) =
    c * (periodicPhase (k 0) x * (periodicPhase (k 1) y * m x y))
  ring

theorem periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul (μ : ℝ) (k : TwoIndex) :
    periodicKernel2 (periodicSecondSymbol1 μ) k =
      (Real.sqrt μ : ℂ) * periodicKernel2 (periodicA1OverDen μ) k := by
  rw [show periodicSecondSymbol1 μ =
      (fun x y => (Real.sqrt μ : ℂ) * periodicA1OverDen μ x y) from
    funext fun x => funext fun y => periodicSecondSymbol1_eq_sqrt_mul μ x y]
  exact periodicKernel2_const_mul _ _ k

theorem periodicKernel2_periodicSecondSymbol2_eq_sqrt_mul (μ : ℝ) (k : TwoIndex) :
    periodicKernel2 (periodicSecondSymbol2 μ) k =
      (Real.sqrt μ : ℂ) * periodicKernel2 (periodicA2OverDen μ) k := by
  rw [show periodicSecondSymbol2 μ =
      (fun x y => (Real.sqrt μ : ℂ) * periodicA2OverDen μ x y) from
    funext fun x => funext fun y => periodicSecondSymbol2_eq_sqrt_mul μ x y]
  exact periodicKernel2_const_mul _ _ k

lemma summable_periodicKernel2_periodicA1OverDen {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicA1OverDen μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicA1OverDen hμ)
    (periodic_x_periodicA1OverDen μ) (periodic_y_periodicA1OverDen μ)

lemma summable_periodicKernel2_periodicA2OverDen {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicA2OverDen μ)) :=
  summable_periodicKernel2_contDiff (contDiff_periodicA2OverDen hμ)
    (periodic_x_periodicA2OverDen μ) (periodic_y_periodicA2OverDen μ)

/-- The exact mass dependence of the second-family `ℓ¹` constant: one factor
`√μ`, with no further approximation. -/
theorem tsum_norm_periodicKernel2_periodicSecondSymbol1 (μ : ℝ) :
    (∑' k, ‖periodicKernel2 (periodicSecondSymbol1 μ) k‖) =
      Real.sqrt μ * ∑' k, ‖periodicKernel2 (periodicA1OverDen μ) k‖ := by
  have h : ∀ k, ‖periodicKernel2 (periodicSecondSymbol1 μ) k‖ =
      Real.sqrt μ * ‖periodicKernel2 (periodicA1OverDen μ) k‖ := by
    intro k
    rw [periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ)]
  simp only [h]
  exact tsum_mul_left

theorem tsum_norm_periodicKernel2_periodicSecondSymbol2 (μ : ℝ) :
    (∑' k, ‖periodicKernel2 (periodicSecondSymbol2 μ) k‖) =
      Real.sqrt μ * ∑' k, ‖periodicKernel2 (periodicA2OverDen μ) k‖ := by
  have h : ∀ k, ‖periodicKernel2 (periodicSecondSymbol2 μ) k‖ =
      Real.sqrt μ * ‖periodicKernel2 (periodicA2OverDen μ) k‖ := by
    intro k
    rw [periodicKernel2_periodicSecondSymbol2_eq_sqrt_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ)]
  simp only [h]
  exact tsum_mul_left

/-! ### Mass-uniform bound on the second-family symbols themselves

This is the `L²`-level content of `eq:mul2`: `μ^{1/2}A_i/(μ+Λ)` is bounded by
`1` for every `μ > 0`.  The mechanism is exact and explicit:
`‖A_i(θ)‖ ≤ 2√(Λ(θ))`, so `√μ‖A_i‖/(μ+Λ) ≤ 2√(μΛ)/(μ+Λ) ≤ 1`. -/

/-- Exact factorization of `‖A₁‖²` through the transverse numerator. -/
lemma normSq_A1_eq (θ₁ θ₂ : ℝ) :
    Complex.normSq (Transverse.A1 θ₁ θ₂) =
      (4 * Real.sin (θ₂ / 2) ^ 2) * (4 * Real.cos (θ₁ / 2) ^ 2) := by
  unfold Transverse.A1
  rw [map_mul, Transverse.normSq_unitExp_sub_one, Transverse.normSq_unitExp_add_one]

lemma normSq_A2_eq (θ₁ θ₂ : ℝ) :
    Complex.normSq (Transverse.A2 θ₁ θ₂) =
      (4 * Real.sin (θ₁ / 2) ^ 2) * (4 * Real.cos (θ₂ / 2) ^ 2) := by
  unfold Transverse.A2
  rw [map_mul, Complex.normSq_neg, Transverse.normSq_unitExp_sub_one,
    Transverse.normSq_unitExp_add_one]

lemma massiveLambda_eq_sin_sq (θ₁ θ₂ : ℝ) :
    massiveLambda θ₁ θ₂ = 4 * Real.sin (θ₁ / 2) ^ 2 + 4 * Real.sin (θ₂ / 2) ^ 2 := by
  unfold massiveLambda
  rw [Transverse.cos_eq_one_sub_two_sin_sq, Transverse.cos_eq_one_sub_two_sin_sq]
  ring

lemma norm_A1_le_two_sqrt_massiveLambda (θ₁ θ₂ : ℝ) :
    ‖Transverse.A1 θ₁ θ₂‖ ≤ 2 * Real.sqrt (massiveLambda θ₁ θ₂) := by
  have hΛ : 0 ≤ massiveLambda θ₁ θ₂ := massiveLambda_nonneg θ₁ θ₂
  have hsq : ‖Transverse.A1 θ₁ θ₂‖ ^ 2 ≤ 4 * massiveLambda θ₁ θ₂ := by
    rw [← Complex.normSq_eq_norm_sq, normSq_A1_eq, massiveLambda_eq_sin_sq]
    nlinarith [sq_nonneg (Real.cos (θ₁ / 2)), sq_nonneg (Real.sin (θ₁ / 2)),
      sq_nonneg (Real.sin (θ₂ / 2)), Real.sin_sq_add_cos_sq (θ₁ / 2)]
  nlinarith [norm_nonneg (Transverse.A1 θ₁ θ₂), Real.sq_sqrt hΛ,
    Real.sqrt_nonneg (massiveLambda θ₁ θ₂)]

lemma norm_A2_le_two_sqrt_massiveLambda (θ₁ θ₂ : ℝ) :
    ‖Transverse.A2 θ₁ θ₂‖ ≤ 2 * Real.sqrt (massiveLambda θ₁ θ₂) := by
  have hΛ : 0 ≤ massiveLambda θ₁ θ₂ := massiveLambda_nonneg θ₁ θ₂
  have hsq : ‖Transverse.A2 θ₁ θ₂‖ ^ 2 ≤ 4 * massiveLambda θ₁ θ₂ := by
    rw [← Complex.normSq_eq_norm_sq, normSq_A2_eq, massiveLambda_eq_sin_sq]
    nlinarith [sq_nonneg (Real.cos (θ₂ / 2)), sq_nonneg (Real.sin (θ₁ / 2)),
      sq_nonneg (Real.sin (θ₂ / 2)), Real.sin_sq_add_cos_sq (θ₂ / 2)]
  nlinarith [norm_nonneg (Transverse.A2 θ₁ θ₂), Real.sq_sqrt hΛ,
    Real.sqrt_nonneg (massiveLambda θ₁ θ₂)]

/-- The mass-uniform symbol bound for the second family, `i = 1`. -/
theorem norm_periodicSecondSymbol1_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖periodicSecondSymbol1 μ x y‖ ≤ 1 := by
  have hΛ : 0 ≤ massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) :=
    massiveLambda_nonneg _ _
  have hdenpos : 0 < massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) :=
    massiveDenominator_pos hμ
  have hden : massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) =
      μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := rfl
  have hcomplex : ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) =
      ((massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [massiveDenominator, massiveLambda_eq_complexGradientSymbol]
  have hdenabs : ‖((massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ)‖ =
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
  have hnorm : ‖periodicSecondSymbol1 μ x y‖ =
      Real.sqrt μ * ‖Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
        massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
    rw [periodicSecondSymbol1_eq_paper, hcomplex, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ), hdenabs]
  rw [hnorm, hden]
  have hA := norm_A1_le_two_sqrt_massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)
  have hAM : 2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) ≤
      μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := by
    rw [Real.sqrt_mul hμ.le]
    nlinarith [sq_nonneg (Real.sqrt μ - Real.sqrt (massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))),
      Real.sq_sqrt hμ.le, Real.sq_sqrt hΛ, Real.sqrt_nonneg μ,
      Real.sqrt_nonneg (massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))]
  have hdenpp : 0 < μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := by linarith
  have hstep : Real.sqrt μ * ‖Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
      (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) ≤
        2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) /
          (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) := by
    apply div_le_div_of_nonneg_right _ hdenpp.le
    rw [Real.sqrt_mul hμ.le]
    nlinarith [hA, Real.sqrt_nonneg μ]
  calc Real.sqrt μ * ‖Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
        (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))
      ≤ 2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) /
          (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) := hstep
    _ ≤ 1 := by
        rw [div_le_one hdenpp]
        exact hAM

/-- The mass-uniform symbol bound for the second family, `i = 2`. -/
theorem norm_periodicSecondSymbol2_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖periodicSecondSymbol2 μ x y‖ ≤ 1 := by
  have hdenpos : 0 < massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) :=
    massiveDenominator_pos hμ
  have hΛ : 0 ≤ massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) :=
    massiveLambda_nonneg _ _
  have hden : massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) =
      μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := rfl
  have hcomplex : ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) =
      ((massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [massiveDenominator, massiveLambda_eq_complexGradientSymbol]
  have hdenabs : ‖((massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ)‖ =
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdenpos]
  have hnorm : ‖periodicSecondSymbol2 μ x y‖ =
      Real.sqrt μ * ‖Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
        massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
    rw [periodicSecondSymbol2_eq_paper, hcomplex, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg μ), hdenabs]
  rw [hnorm, hden]
  have hA := norm_A2_le_two_sqrt_massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)
  have hAM : 2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) ≤
      μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := by
    rw [Real.sqrt_mul hμ.le]
    nlinarith [sq_nonneg (Real.sqrt μ - Real.sqrt (massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))),
      Real.sq_sqrt hμ.le, Real.sq_sqrt hΛ, Real.sqrt_nonneg μ,
      Real.sqrt_nonneg (massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))]
  have hdenpp : 0 < μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y) := by linarith
  have hstep : Real.sqrt μ * ‖Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
      (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) ≤
        2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) /
          (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) := by
    apply div_le_div_of_nonneg_right _ hdenpp.le
    rw [Real.sqrt_mul hμ.le]
    nlinarith [hA, Real.sqrt_nonneg μ]
  calc Real.sqrt μ * ‖Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y)‖ /
        (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y))
      ≤ 2 * Real.sqrt (μ * massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) /
          (μ + massiveLambda (2 * Real.pi * x) (2 * Real.pi * y)) := hstep
    _ ≤ 1 := by
        rw [div_le_one hdenpp]
        exact hAM

/-! ### All-`Lp` transference on the actual phase-augmented stationary model -/

/-- **All-`Lp` bound for the literal second-family multiplier `i = 1`.**
The constant is the exact `ℓ¹` norm of the literal kernel; `p` is arbitrary
and `D` is an arbitrary existing stationary model. -/
theorem norm_convolutionOperator_periodicSecondSymbol1_le
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))‖ ≤
      ∑' n, ‖periodicKernel2 (periodicSecondSymbol1 μ) n‖ :=
  MassiveHeat.norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicSecondSymbol1 hμ)
    (periodic_x_periodicSecondSymbol1 μ) (periodic_y_periodicSecondSymbol1 μ)

/-- **All-`Lp` bound for the literal second-family multiplier `i = 2`.** -/
theorem norm_convolutionOperator_periodicSecondSymbol2_le
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ))‖ ≤
      ∑' n, ‖periodicKernel2 (periodicSecondSymbol2 μ) n‖ :=
  MassiveHeat.norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicSecondSymbol2 hμ)
    (periodic_x_periodicSecondSymbol2 μ) (periodic_y_periodicSecondSymbol2 μ)

/-- **All-`Lp` bound for literal `b₂A₁/(μ+Λ)`.** -/
theorem norm_convolutionOperator_periodicB2A1_le
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ))‖ ≤
      ∑' n, ‖periodicKernel2 (periodicB2A1 μ) n‖ :=
  MassiveHeat.norm_convolutionOperator_smoothPeriodicKernel2_contDiff_le D p
    (contDiff_periodicB2A1 hμ)
    (periodic_x_periodicB2A1 μ) (periodic_y_periodicB2A1 μ)

/-- The same second-family bound with the exact `√μ` mass factor isolated. -/
theorem norm_convolutionOperator_periodicSecondSymbol1_le_sqrt_mul
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))‖ ≤
      Real.sqrt μ * ∑' n, ‖periodicKernel2 (periodicA1OverDen μ) n‖ := by
  rw [← tsum_norm_periodicKernel2_periodicSecondSymbol1]
  exact norm_convolutionOperator_periodicSecondSymbol1_le D p hμ

/-- The same second-family bound for `i = 2` with the exact `√μ` factor. -/
theorem norm_convolutionOperator_periodicSecondSymbol2_le_sqrt_mul
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol2 μ))‖ ≤
      Real.sqrt μ * ∑' n, ‖periodicKernel2 (periodicA2OverDen μ) n‖ := by
  rw [← tsum_norm_periodicKernel2_periodicSecondSymbol2]
  exact norm_convolutionOperator_periodicSecondSymbol2_le D p hμ

/-- Pointwise (in the observable) form of the second-family all-`Lp` bound. -/
theorem norm_convolutionOperator_periodicSecondSymbol1_apply_le
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ)) v‖ ≤
      (∑' z, ‖MassiveHeat.smoothPeriodicKernel2Lattice
        (periodicSecondSymbol1 μ) z‖) * ‖v‖ :=
  InfiniteVolume.PhaseAugmented.norm_convolutionOperator_apply_le D p
    (MassiveHeat.summable_smoothPeriodicKernel2Lattice
      (contDiff_periodicSecondSymbol1 hμ)
      (periodic_x_periodicSecondSymbol1 μ) (periodic_y_periodicSecondSymbol1 μ)) v

/-- The exact convergent convolution series for the second family, with no
kernel reversal: displacement `z` multiplies the translate by `z`. -/
theorem convolutionOperator_periodicSecondSymbol1_apply
    (D : InfiniteVolume.StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ}
    (hμ : 0 < μ) (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ)) v =
      ∑' z, MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ) z •
        InfiniteVolume.PhaseAugmented.translateLp D p z v :=
  InfiniteVolume.PhaseAugmented.convolutionOperator_apply D p
    (MassiveHeat.summable_smoothPeriodicKernel2Lattice
      (contDiff_periodicSecondSymbol1 hμ)
      (periodic_x_periodicSecondSymbol1 μ) (periodic_y_periodicSecondSymbol1 μ)) v

#print axioms periodicSecondSymbol1_eq_paper
#print axioms periodicSecondSymbol2_eq_paper
#print axioms periodicB2A1_eq_paper
#print axioms periodicSecondSymbol1_eq_sqrt_mul
#print axioms periodicB2A1_eq_neg_swap
#print axioms periodic_x_periodicSecondSymbol1
#print axioms periodic_y_periodicSecondSymbol1
#print axioms periodic_x_periodicB2A1
#print axioms contDiff_periodicSecondSymbol1
#print axioms contDiff_periodicSecondSymbol2
#print axioms contDiff_periodicB2A1
#print axioms periodicSecondSymbol1Kernel_eq_periodicKernel2
#print axioms periodicB2A1Kernel_eq_periodicKernel2
#print axioms summable_periodicKernel2_periodicSecondSymbol1
#print axioms summable_periodicKernel2_periodicSecondSymbol2
#print axioms summable_periodicKernel2_periodicB2A1
#print axioms periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul
#print axioms tsum_norm_periodicKernel2_periodicSecondSymbol1
#print axioms norm_periodicSecondSymbol1_le
#print axioms norm_periodicSecondSymbol2_le
#print axioms norm_convolutionOperator_periodicSecondSymbol1_le
#print axioms norm_convolutionOperator_periodicSecondSymbol2_le
#print axioms norm_convolutionOperator_periodicB2A1_le
#print axioms norm_convolutionOperator_periodicSecondSymbol1_le_sqrt_mul

end

end MassiveMultiplier
end SquareIce
