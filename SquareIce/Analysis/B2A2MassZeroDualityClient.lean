import SquareIce.Analysis.B2A2MassZeroDuality
import SquareIce.Analysis.B2A2MassZeroRawL2Client

set_option warningAsError true

/-!
# Concrete raw delta clients of mass-zero B2A2 duality

These computations use the literal paper symbol and raw `ℓ²` norms.  They are
checks of the dual endpoint, not phase-carrier or augmented-action estimates.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroDuality.Client

noncomputable section

open SquareIce.MassiveMultiplier SquareIce.MassiveMultiplier.MassZeroDuality
open Transverse DiscreteMikhlin

/-- The dual symbol is the conjugate of the exact manuscript quotient, not a
continuous or positive-mass replacement. -/
theorem massZeroAdjoint_symbol_is_literal_paper_conjugate (z : TwoTorus) :
    massZeroAdjointB2A2SymbolTorus z =
      conj ((unitExp (2 * Real.pi * representative z 1) - 1) *
        Transverse.A2 (2 * Real.pi * representative z 0)
          (2 * Real.pi * representative z 1) /
        (((0 : ℝ) + complexGradientSymbol (2 * Real.pi * representative z 0)
          (2 * Real.pi * representative z 1) : ℝ) : ℂ)) := by
  unfold massZeroAdjointB2A2SymbolTorus b2A2SymbolTorus
  rw [periodicB2A2Coefficient_eq_paper]

/-- Literal dual raw convolution on a unit delta vector. -/
theorem massZero_dual_delta_convolution (n m : TwoIndex) :
    kernelConvolution massZeroAdjointB2A2Kernel
      (fun k => (lp.single 2 m (1 : ℂ) : lp (fun _ : TwoIndex => ℂ) 2) k) n =
      massZeroAdjointB2A2Kernel (n - m) := by
  rw [kernelConvolution_massZeroAdjointB2A2_eq,
    massZeroB2A2MultiplierOperator_adjoint_single]

/-- The dual delta remains a contraction in the raw norm. -/
theorem massZero_dual_unit_delta_output (m : TwoIndex) :
    ‖massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ))‖ ≤ 1 := by
  have h := norm_massZeroB2A2MultiplierOperator_adjoint_apply_le
    (lp.single 2 m (1 : ℂ))
  simpa using h

/-- A fully evaluated basis pairing checks the displacement and conjugation
conventions simultaneously. -/
theorem massZero_delta_adjoint_delta_pairing (n m : TwoIndex) :
    inner ℂ (lp.single 2 n (1 : ℂ))
      (massZeroB2A2MultiplierOperator.adjoint (lp.single 2 m (1 : ℂ))) =
      conj (periodicB2A2Kernel 0 (m - n)) := by
  rw [inner_massZeroB2A2MultiplierOperator_single_right,
    massZeroB2A2MultiplierOperator_single]

/-- The raw dual endpoint has exactly the `HasStrongType` shape consumed by
`L²` phase transference, while remaining only a raw-space statement. -/
theorem massZero_dual_raw_strong_two_endpoint :
    HasStrongType (kernelConvolution massZeroAdjointB2A2Kernel) 2 2
      Measure.count Measure.count 1 :=
  hasStrongType_two_kernelConvolution_massZeroAdjointB2A2_zero

end

end SquareIce.MassiveMultiplier.MassZeroDuality.Client
