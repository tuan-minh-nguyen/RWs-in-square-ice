import SquareIce.Analysis.B2A2MassZeroRawL2

set_option warningAsError true

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.MassZeroClient

noncomputable section

open SquareIce MassiveMultiplier Transverse DiscreteMikhlin

/-- The exact manuscript numerator/denominator at zero mass; this is not a
smoothed replacement symbol. -/
theorem massZero_symbol_is_paper_symbol (x y : ℝ) :
    periodicB2A2Coefficient 0 x y =
      (unitExp (2 * Real.pi * y) - 1) *
        Transverse.A2 (2 * Real.pi * x) (2 * Real.pi * y) /
        (((0 : ℝ) + complexGradientSymbol (2 * Real.pi * x)
          (2 * Real.pi * y) : ℝ) : ℂ) :=
  periodicB2A2Coefficient_eq_paper 0 x y

/-- A unit raw delta vector has output norm at most one. -/
theorem massZero_unit_delta_output (m : TwoIndex) :
    ‖massZeroB2A2MultiplierOperator (lp.single 2 m (1 : ℂ))‖ ≤ 1 := by
  have h := norm_massZeroB2A2MultiplierOperator_apply_le
    (lp.single 2 m (1 : ℂ))
  simpa using h

/-- Literal delta-input raw convolution reduces to the mass-zero Fourier
kernel with the same translation sign as the matrix coefficients. -/
theorem massZero_raw_delta_convolution (n m : TwoIndex) :
    kernelConvolution (periodicB2A2Kernel 0)
      (fun k => (lp.single 2 m (1 : ℂ) : lp (fun _ : TwoIndex => ℂ) 2) k) n =
      periodicB2A2Kernel 0 (n - m) := by
  rw [kernelConvolution_periodicB2A2_zero_eq,
    massZeroB2A2MultiplierOperator_single]

/-- The raw strong endpoint applies directly at mass zero, with no retained
positive-mass or summability premise. -/
theorem massZero_raw_strong_two_endpoint :
    HasStrongType (kernelConvolution (periodicB2A2Kernel 0)) 2 2
      Measure.count Measure.count 1 :=
  hasStrongType_two_kernelConvolution_periodicB2A2_zero

end
end SquareIce.MassiveMultiplier.MassZeroClient
