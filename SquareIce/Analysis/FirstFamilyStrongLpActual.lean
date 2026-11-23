import SquareIce.Analysis.FirstFamilyStrongLpDual
import SquareIce.Analysis.FirstFamilyAdjointWeakOneOne
import SquareIce.Analysis.PrimalStrongLp

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Actual high-exponent strong type, obtained from the literal adjoint
weak-(1,1) theorem with the same positive finite constant as the primal. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_two_lt_actual
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        b1A2MassiveWeakConstantNN 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) := by
  apply hasStrongType_kernelConvolution_massiveB1A2_two_lt_of_adjoint_weak hμ
    b1A2MassiveWeakConstantNN_pos hp hpTop
  rw [coe_b1A2MassiveWeakConstantNN]
  exact hasWeakType_one_one_massiveAdjointB1A2_actual hμ

end
end SquareIce.MassiveMultiplier
