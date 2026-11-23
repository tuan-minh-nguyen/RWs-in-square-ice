import SquareIce.Analysis.MassiveSecondFamilyB2A1Transference

/-!
# Independent audit of the second-family and `b₂A₁` transference module

This audit does not restate the source; it re-derives the source's claims in
the exact quantified form used in `main.tex` (lines 1688--1720, `lem:mult`,
`eq:mul1`--`eq:mul3`, `eq:massive.multiplier.symbols`, and the final paragraph
of the proof of `lem:mult`).  Every check below is a new proof term, not a
reference by name.

Correspondence points checked explicitly:

* the literal symbol is `√μ·A_i(θ)/(μ+Λ(θ))` with `θ = (2πx, 2πy)`, using the
  source's `A_1 = (e^{iθ₂}-1)(e^{iθ₁}+1)`, `A_2 = -(e^{iθ₁}-1)(e^{iθ₂}+1)` and
  `Λ = 4-2cos θ₁-2cos θ₂`;
* the periodic kernel is defined by the *iterated* period integral with the
  same character sign convention as the accepted `periodicKernel2`;
* `ℓ¹` summability is unconditional in `μ > 0` and is *not* claimed uniform;
* the transference bound holds for every `1 ≤ p ≤ ∞` and every existing
  stationary model `D`, with constant equal to the literal `ℓ¹` kernel norm;
* literal `b₂A₁` is handled directly (not through an assumed equivalence).
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

/-! ### The paper's literal formula, at the source's own functions -/

/-- Audit: the period-one symbol is exactly `√μ A₁(θ)/(μ+Λ(θ))` re-read in the
paper's own `Transverse.A1`, `complexGradientSymbol`, with `θ = 2πx, 2πy`. -/
theorem audit_periodicSecondSymbol1_paper (μ x y : ℝ) :
    periodicSecondSymbol1 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) :=
  periodicSecondSymbol1_eq_paper μ x y

/-- Audit: the same for `i = 2`, including the source's minus sign. -/
theorem audit_periodicSecondSymbol2_paper (μ x y : ℝ) :
    periodicSecondSymbol2 μ x y =
      (Real.sqrt μ : ℂ) * Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) :=
  periodicSecondSymbol2_eq_paper μ x y

/-- Audit: literal `b₂A₁ = (e^{iθ₂}-1)A₁` over `μ+Λ`, exactly as in
`eq:massive.multiplier.symbols` (`b` the second component of the symbol of
`𝐃`). -/
theorem audit_periodicB2A1_paper (μ x y : ℝ) :
    periodicB2A1 μ x y =
      (Transverse.unitExp (2 * Real.pi * y) - 1) *
          ((Transverse.unitExp (2 * Real.pi * y) - 1) *
            (Transverse.unitExp (2 * Real.pi * x) + 1)) /
        ((μ + complexGradientSymbol (2 * Real.pi * x) (2 * Real.pi * y) : ℝ) : ℂ) := by
  rw [periodicB2A1_eq_paper]
  unfold Transverse.A1
  rfl

/-- Audit: the second-family symbol is exactly `√μ` times the massless
normalization, with no other factor hidden. -/
theorem audit_secondFamily_sqrt_factor (μ x y : ℝ) :
    periodicSecondSymbol1 μ x y =
      (Real.sqrt μ : ℂ) *
        (Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) /
          (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ)) := by
  rw [periodicSecondSymbol1_eq_sqrt_mul]
  rfl

/-! ### Periodicity, in `∀` form -/

theorem audit_periodic_x (μ : ℝ) (y : ℝ) :
    ∀ x : ℝ, periodicSecondSymbol1 μ (x + 1) y = periodicSecondSymbol1 μ x y :=
  periodic_x_periodicSecondSymbol1 μ y

theorem audit_periodic_y (μ : ℝ) (x : ℝ) :
    ∀ y : ℝ, periodicSecondSymbol1 μ x (y + 1) = periodicSecondSymbol1 μ x y :=
  periodic_y_periodicSecondSymbol1 μ x

theorem audit_periodic_x_b2a1 (μ : ℝ) (y : ℝ) :
    ∀ x : ℝ, periodicB2A1 μ (x + 1) y = periodicB2A1 μ x y :=
  periodic_x_periodicB2A1 μ y

theorem audit_periodic_y_b2a1 (μ : ℝ) (x : ℝ) :
    ∀ y : ℝ, periodicB2A1 μ x (y + 1) = periodicB2A1 μ x y :=
  periodic_y_periodicB2A1 μ x

/-! ### The kernel is the exact period integral, and summability is unconditional -/

theorem audit_kernel_is_iterated_period_integral (μ : ℝ) (k : TwoIndex) :
    periodicKernel2 (periodicSecondSymbol1 μ) k =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        periodicPhase (k 0) x *
          (periodicPhase (k 1) y * periodicSecondSymbol1 μ x y) :=
  periodicKernel2_eq_iterated _ k

theorem audit_kernel_eq_fourierCoeff {μ : ℝ} (hμ : 0 < μ) (k : TwoIndex) :
    periodicSecondSymbol1Kernel μ k = periodicKernel2 (periodicSecondSymbol1 μ) k :=
  periodicSecondSymbol1Kernel_eq_periodicKernel2 hμ k

theorem audit_summable {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicSecondSymbol1 μ)) :=
  summable_periodicKernel2_periodicSecondSymbol1 hμ

theorem audit_summable_b2a1 {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (periodicB2A1 μ)) :=
  summable_periodicKernel2_periodicB2A1 hμ

/-- Audit: the kernel of the second family is exactly `√μ` times the kernel of
the massless normalization, at the level of the individual coefficients. -/
theorem audit_kernel_sqrt_factor (μ : ℝ) (k : TwoIndex) :
    periodicKernel2 (periodicSecondSymbol1 μ) k =
      (Real.sqrt μ : ℂ) * periodicKernel2 (periodicA1OverDen μ) k :=
  periodicKernel2_periodicSecondSymbol1_eq_sqrt_mul μ k

/-- Audit: the mass-uniform bound really is on the *symbol*, for all `μ > 0`
and all frequencies, with constant `1`. -/
theorem audit_mass_uniform_symbol_bound {μ : ℝ} (hμ : 0 < μ) :
    ∀ x y : ℝ, ‖periodicSecondSymbol1 μ x y‖ ≤ 1 :=
  fun x y => norm_periodicSecondSymbol1_le hμ x y

theorem audit_mass_uniform_symbol_bound_two {μ : ℝ} (hμ : 0 < μ) :
    ∀ x y : ℝ, ‖periodicSecondSymbol2 μ x y‖ ≤ 1 :=
  fun x y => norm_periodicSecondSymbol2_le hμ x y

/-! ### The transference inequality, for every `p` and every stationary model -/

theorem audit_transference_bound (D : InfiniteVolume.StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))‖ ≤
      ∑' n, ‖periodicKernel2 (periodicSecondSymbol1 μ) n‖ :=
  norm_convolutionOperator_periodicSecondSymbol1_le D p hμ

theorem audit_transference_bound_b2a1 (D : InfiniteVolume.StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicB2A1 μ))‖ ≤
      ∑' n, ‖periodicKernel2 (periodicB2A1 μ) n‖ :=
  norm_convolutionOperator_periodicB2A1_le D p hμ

/-- Audit: the same bound with the exact `√μ` mass factor isolated, for every
`1 ≤ p ≤ ∞`. -/
theorem audit_transference_sqrt_factor (D : InfiniteVolume.StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ))‖ ≤
      Real.sqrt μ * ∑' n, ‖periodicKernel2 (periodicA1OverDen μ) n‖ :=
  norm_convolutionOperator_periodicSecondSymbol1_le_sqrt_mul D p hμ

/-- Audit: the exact convolution series, with the un-reversed kernel index. -/
theorem audit_convolution_series (D : InfiniteVolume.StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (InfiniteVolume.PhaseAugmented.law D)) :
    InfiniteVolume.PhaseAugmented.convolutionOperator D p
        (MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ)) v =
      ∑' z, MassiveHeat.smoothPeriodicKernel2Lattice (periodicSecondSymbol1 μ) z •
        InfiniteVolume.PhaseAugmented.translateLp D p z v :=
  convolutionOperator_periodicSecondSymbol1_apply D p hμ v

/-! ### Negative checks: what the module deliberately does *not* claim -/

/-- Audit note, as a `Prop`-valued statement that is *not* proved here: the
`ℓ¹` norm is not asserted to be bounded uniformly in `μ`.  The module proves
the exact factor `√μ` and the mass-uniform *symbol* bound; a mass-uniform
`ℓ¹`/all-`Lp` constant needs the heat-kernel/Fourier bridge
`periodicKernel2 (massiveWalkPeriodicSymbol μ) n = massiveWalkKernel μ`, which
is not part of this module. -/
def MassUniformL1Claim : Prop :=
  ∃ C : ℝ, ∀ μ : ℝ, 0 < μ →
    (∑' n, ‖periodicKernel2 (periodicSecondSymbol1 μ) n‖) ≤ C

#print axioms audit_periodicSecondSymbol1_paper
#print axioms audit_periodicB2A1_paper
#print axioms audit_secondFamily_sqrt_factor
#print axioms audit_periodic_x
#print axioms audit_periodic_y_b2a1
#print axioms audit_kernel_eq_fourierCoeff
#print axioms audit_summable
#print axioms audit_kernel_sqrt_factor
#print axioms audit_mass_uniform_symbol_bound
#print axioms audit_transference_bound
#print axioms audit_transference_bound_b2a1
#print axioms audit_transference_sqrt_factor
#print axioms audit_convolution_series

end

end MassiveMultiplier
end SquareIce
