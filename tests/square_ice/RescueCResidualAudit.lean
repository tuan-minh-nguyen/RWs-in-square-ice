import SquareIce.Analysis.MassiveSecondFamilyB2A1Transference
import SquareIce.Analysis.MassiveResolventGenerating
import SquareIce.Analysis.MassiveWalkKernelIdentification

/-!
# Independent exactness audit of rescue C

The first group identifies the positive-mass walk denominator with the
`massiveDenominator` used by the literal second-family symbols.  The second
checks the Fourier character signs by proving exact coordinate-shift formulae
for `periodicKernel2`.  No heat/Fourier bridge is assumed or proved here.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce
namespace MassiveMultiplier

noncomputable section

open Transverse DiscreteMikhlin

/-- The rate-four walk denominator is literally `μ + Λ` in period-one
coordinates; there is no missing factor of two or four. -/
theorem audit_massiveWalk_denominator (μ x y : ℝ) :
    MassiveHeat.massiveWalkPeriodicDenominator μ x y =
      massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) := by
  unfold MassiveHeat.massiveWalkPeriodicDenominator massiveDenominator massiveLambda
  ring

/-- The walk symbol is the reciprocal of the denominator used by rescue C. -/
theorem audit_massiveWalk_symbol (μ x y : ℝ) :
    MassiveHeat.massiveWalkPeriodicSymbol μ x y =
      (massiveDenominator μ (2 * Real.pi * x) (2 * Real.pi * y) : ℂ)⁻¹ := by
  unfold MassiveHeat.massiveWalkPeriodicSymbol
  rw [audit_massiveWalk_denominator]

/-- Exact factorization through the actual walk resolvent symbol. -/
theorem audit_periodicA1OverDen_via_walk (μ x y : ℝ) :
    periodicA1OverDen μ x y =
      Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) *
        MassiveHeat.massiveWalkPeriodicSymbol μ x y := by
  rw [audit_massiveWalk_symbol]
  unfold periodicA1OverDen
  rw [div_eq_mul_inv]

/-- Exact factorization through the actual walk resolvent symbol, `i = 2`. -/
theorem audit_periodicA2OverDen_via_walk (μ x y : ℝ) :
    periodicA2OverDen μ x y =
      Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) *
        MassiveHeat.massiveWalkPeriodicSymbol μ x y := by
  rw [audit_massiveWalk_symbol]
  unfold periodicA2OverDen
  rw [div_eq_mul_inv]

/-- The literal second-family symbol has exactly one factor `sqrt μ` outside
the walk resolvent and the literal numerator `A₁`. -/
theorem audit_periodicSecondSymbol1_via_walk (μ x y : ℝ) :
    periodicSecondSymbol1 μ x y =
      (Real.sqrt μ : ℂ) *
        (Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y) *
          MassiveHeat.massiveWalkPeriodicSymbol μ x y) := by
  rw [periodicSecondSymbol1_eq_sqrt_mul, audit_periodicA1OverDen_via_walk]

/-- The literal second-family symbol has exactly one factor `sqrt μ` outside
the walk resolvent and the literal numerator `A₂`, including its minus sign. -/
theorem audit_periodicSecondSymbol2_via_walk (μ x y : ℝ) :
    periodicSecondSymbol2 μ x y =
      (Real.sqrt μ : ℂ) *
        (Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) *
          MassiveHeat.massiveWalkPeriodicSymbol μ x y) := by
  rw [periodicSecondSymbol2_eq_sqrt_mul, audit_periodicA2OverDen_via_walk]

/-- Literal `b₂A₁` has numerator
`(e^{iθ₂}-1)²(e^{iθ₁}+1)` and exactly the walk resolvent denominator. -/
theorem audit_periodicB2A1_via_walk (μ x y : ℝ) :
    periodicB2A1 μ x y =
      ((Transverse.unitExp (2 * Real.pi * y) - 1) *
        Transverse.A1 (2 * Real.pi * x) (2 * Real.pi * y)) *
          MassiveHeat.massiveWalkPeriodicSymbol μ x y := by
  rw [audit_massiveWalk_symbol]
  unfold periodicB2A1 firstFamilyB2A1
  rw [div_eq_mul_inv]

/-- Subtract one in the first Fourier index. -/
def fourierShiftX (n : TwoIndex) : TwoIndex :=
  fun i => n i - if i = 0 then 1 else 0

/-- Subtract one in the second Fourier index. -/
def fourierShiftY (n : TwoIndex) : TwoIndex :=
  fun i => n i - if i = 1 then 1 else 0

@[simp] lemma fourierShiftX_zero (n : TwoIndex) :
    fourierShiftX n 0 = n 0 - 1 := by simp [fourierShiftX]

@[simp] lemma fourierShiftX_one (n : TwoIndex) :
    fourierShiftX n 1 = n 1 := by simp [fourierShiftX]

@[simp] lemma fourierShiftY_zero (n : TwoIndex) :
    fourierShiftY n 0 = n 0 := by simp [fourierShiftY]

@[simp] lemma fourierShiftY_one (n : TwoIndex) :
    fourierShiftY n 1 = n 1 - 1 := by simp [fourierShiftY]

/-- Positive angular frequency is precisely one negative `periodicPhase`
index. -/
theorem audit_unitExp_two_pi (x : ℝ) :
    Transverse.unitExp (2 * Real.pi * x) = periodicPhase (-1) x := by
  unfold Transverse.unitExp periodicPhase
  congr 1
  push_cast
  ring

/-- Index decrement in the negative-character convention. -/
theorem audit_periodicPhase_sub_one (n : ℤ) (x : ℝ) :
    periodicPhase (n - 1) x =
      periodicPhase n x * Transverse.unitExp (2 * Real.pi * x) := by
  rw [audit_unitExp_two_pi]
  unfold periodicPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplication by `e^{2πix}` decrements the first coefficient index, with
no character-conjugation or index reversal hidden in the definition. -/
theorem audit_periodicKernel2_unitExp_x (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2
        (fun x y => Transverse.unitExp (2 * Real.pi * x) * m x y) n =
      periodicKernel2 m (fourierShiftX n) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [fourierShiftX_zero, fourierShiftX_one]
  rw [audit_periodicPhase_sub_one]
  ring

/-- Multiplication by `e^{2πiy}` decrements the second coefficient index. -/
theorem audit_periodicKernel2_unitExp_y (m : ℝ → ℝ → ℂ) (n : TwoIndex) :
    periodicKernel2
        (fun x y => Transverse.unitExp (2 * Real.pi * y) * m x y) n =
      periodicKernel2 m (fourierShiftY n) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  simp only [fourierShiftY_zero, fourierShiftY_one]
  rw [audit_periodicPhase_sub_one]
  ring

/-- The formerly residual analytic input, now proved independently in
`MassiveWalkKernelIdentification`.  The proposition is retained to compare the
interface without renaming it. -/
def MassiveWalkKernelFourierIdentity : Prop :=
  ∀ {μ : ℝ}, 0 < μ → ∀ n : TwoIndex,
    periodicKernel2 (MassiveHeat.massiveWalkPeriodicSymbol μ) n =
      ((MassiveHeat.massiveWalkKernel μ) (finTwoArrowEquiv ℤ n) : ℂ)

/-- The same identity on the actual square lattice, in exactly the form needed
by `convolutionOperator`. -/
def MassiveWalkKernelLatticeIdentity : Prop :=
  ∀ {μ : ℝ}, 0 < μ → ∀ z : ℤ × ℤ,
    MassiveHeat.smoothPeriodicKernel2Lattice
        (MassiveHeat.massiveWalkPeriodicSymbol μ) z =
      ((MassiveHeat.massiveWalkKernel μ) z : ℂ)

/-- The Fourier-indexed and lattice-indexed residual interfaces are identical;
in particular `finTwoArrowEquiv`, not its inverse, applies to a `TwoIndex`. -/
theorem audit_massiveWalkIdentity_iff_lattice :
    MassiveWalkKernelFourierIdentity ↔ MassiveWalkKernelLatticeIdentity := by
  constructor
  · intro h μ hμ z
    unfold MassiveHeat.smoothPeriodicKernel2Lattice
    simpa only [Equiv.apply_symm_apply] using h hμ ((finTwoArrowEquiv ℤ).symm z)
  · intro h μ hμ n
    have hn := h hμ (finTwoArrowEquiv ℤ n)
    unfold MassiveHeat.smoothPeriodicKernel2Lattice at hn
    simpa only [Equiv.symm_apply_apply] using hn

theorem massiveWalkKernelFourierIdentity_proved : MassiveWalkKernelFourierIdentity := by
  intro μ hμ n
  exact MassiveHeat.ComplexJacobiAnger.periodicKernel2_massiveWalkPeriodicSymbol_eq_massiveWalkKernel hμ n

theorem massiveWalkKernelLatticeIdentity_proved : MassiveWalkKernelLatticeIdentity :=
  audit_massiveWalkIdentity_iff_lattice.mp massiveWalkKernelFourierIdentity_proved

#print axioms massiveWalkKernelFourierIdentity_proved
#print axioms massiveWalkKernelLatticeIdentity_proved

#print axioms audit_massiveWalk_denominator
#print axioms audit_massiveWalk_symbol
#print axioms audit_periodicA1OverDen_via_walk
#print axioms audit_periodicA2OverDen_via_walk
#print axioms audit_periodicSecondSymbol1_via_walk
#print axioms audit_periodicSecondSymbol2_via_walk
#print axioms audit_periodicB2A1_via_walk
#print axioms audit_unitExp_two_pi
#print axioms audit_periodicPhase_sub_one
#print axioms audit_periodicKernel2_unitExp_x
#print axioms audit_periodicKernel2_unitExp_y
#print axioms audit_massiveWalkIdentity_iff_lattice
#print axioms MassiveHeat.summable_massiveWalkKernel
#print axioms MassiveHeat.tsum_abs_massiveWalkKernel_firstDifference_le
#print axioms MassiveHeat.tsum_abs_massiveWalkKernel_secondDifference_le

end
end MassiveMultiplier
end SquareIce
