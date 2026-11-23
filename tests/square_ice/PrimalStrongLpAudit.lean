import SquareIce.Analysis.PrimalStrongLp

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set
open SquareIce.MassiveMultiplier

#print axioms SquareIce.MassiveMultiplier.b1A2MassiveWeakConstant
#print axioms SquareIce.MassiveMultiplier.b1A2LowEndpointConstant_ne_top
#print axioms SquareIce.MassiveMultiplier.b1A2LowEndpointConstant_pos
#print axioms SquareIce.MassiveMultiplier.b1A2LowModelZeroWeakConstant_pos
#print axioms SquareIce.MassiveMultiplier.b1A2MassiveWeakConstant_ne_top
#print axioms SquareIce.MassiveMultiplier.b1A2MassiveWeakConstant_pos
#print axioms SquareIce.MassiveMultiplier.b1A2MassiveWeakConstantNN
#print axioms SquareIce.MassiveMultiplier.coe_b1A2MassiveWeakConstantNN
#print axioms SquareIce.MassiveMultiplier.b1A2MassiveWeakConstantNN_pos
#print axioms SquareIce.MassiveMultiplier.hasWeakType_one_one_massiveB1A2_actual_nnreal
#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_actual
#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_actual'

#check @SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_actual'
#check @SquareIce.MassiveMultiplier.b1A2MassiveWeakConstant_ne_top
#check @SquareIce.MassiveMultiplier.b1A2MassiveWeakConstant_pos

-- Downstream application at a concrete interior exponent.  This intentionally
-- supplies only positivity of the mass and membership of `3/2` in `Ioo 1 2`.
example {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) (3 / 2) (3 / 2)
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (3 / 2) b1A2MassiveWeakConstantNN 2 1
        (interpolationParameterOneTwo (3 / 2)) : ℝ≥0) : ℝ≥0∞) := by
  apply hasStrongType_kernelConvolution_massiveB1A2_actual' hμ
  constructor
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

-- The NNReal witness really is the original full ENNReal constant.
example : (b1A2MassiveWeakConstantNN : ℝ≥0∞) =
    b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
      b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
      b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
      (ENNReal.ofReal (b1A2LowDenominatorL1Bound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound)) := by
  rw [coe_b1A2MassiveWeakConstantNN]
  rfl
