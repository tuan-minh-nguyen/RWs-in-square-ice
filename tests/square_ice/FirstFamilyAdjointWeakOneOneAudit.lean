import SquareIce.Analysis.FirstFamilyAdjointWeakOneOne

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal
open Filter MeasureTheory Set Complex
open SquareIce.MassiveMultiplier

-- Independent-import downstream application: all quantifiers, the literal
-- adjoint kernel, both counting measures, and the full primal constant remain.
example {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count
      (b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
        b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
        b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
        (ENNReal.ofReal (b1A2LowDenominatorL1Bound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound))) :=
  hasWeakType_one_one_massiveAdjointB1A2_actual hμ

-- A distribution-level consumer need not pass through weak norms or toReal.
example (f : TwoIndex → ℂ) (t : ℝ≥0∞) :
    distribution (signedReflection f) t Measure.count =
      distribution f t Measure.count :=
  distribution_signedReflection f t

#print SquareIce.MassiveMultiplier.hasWeakType_one_one_massiveAdjointB1A2_actual

#print axioms SquareIce.MassiveMultiplier.signedReflection
#print axioms SquareIce.MassiveMultiplier.signedReflection_apply
#print axioms SquareIce.MassiveMultiplier.signedReflection_signedReflection
#print axioms SquareIce.MassiveMultiplier.measurePreserving_neg_twoIndex_count
#print axioms SquareIce.MassiveMultiplier.eLpNorm_signedReflection
#print axioms SquareIce.MassiveMultiplier.memLp_signedReflection
#print axioms SquareIce.MassiveMultiplier.distribution_signedReflection
#print axioms SquareIce.MassiveMultiplier.wnorm_one_signedReflection
#print axioms SquareIce.MassiveMultiplier.kernelConvolution_massiveAdjoint_eq_signedReflection
#print axioms SquareIce.MassiveMultiplier.hasWeakType_one_one_kernelConvolution_massiveAdjointB1A2_of_primal
#print axioms SquareIce.MassiveMultiplier.hasWeakType_one_one_massiveAdjointB1A2_actual
#print axioms SquareIce.MassiveMultiplier.b1A2LowEndpointConstant_ne_top
#print axioms SquareIce.MassiveMultiplier.b1A2MassiveAdjointWeakConstant_ne_top
