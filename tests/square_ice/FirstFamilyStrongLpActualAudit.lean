import SquareIce.Analysis.FirstFamilyStrongLpActual

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set
open SquareIce.MassiveMultiplier

#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_two_lt_actual
#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_two_lt_of_adjoint_weak
#print axioms SquareIce.MassiveMultiplier.conjExponent_mem_Ioo_of_two_lt
#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_of_adjoint
#print axioms SquareIce.MassiveMultiplier.finite_dual_bound_kernelConvolution
#print axioms SquareIce.MassiveMultiplier.kernelConvolution_pairing_finset
#print axioms SquareIce.MassiveMultiplier.conj_mul_phaseDualWeight
#print axioms SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveAdjointB1A2_of_weak_one_one'

#check @SquareIce.MassiveMultiplier.hasStrongType_kernelConvolution_massiveB1A2_two_lt_actual

example {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 5 5
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent 5)
        b1A2MassiveWeakConstantNN 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent 5)) : ℝ≥0) : ℝ≥0∞) := by
  exact hasStrongType_kernelConvolution_massiveB1A2_two_lt_actual hμ
    (by norm_num) (by norm_num)
