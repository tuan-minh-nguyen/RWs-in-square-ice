import SquareIce.Analysis.FirstFamilyFullRangeLp

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

/- Endpoint transport declarations used from the accepted adjoint source. -/
#print axioms signedReflection
#print axioms signedReflection_apply
#print axioms signedReflection_signedReflection
#print axioms measurePreserving_neg_twoIndex_count
#print axioms eLpNorm_signedReflection
#print axioms memLp_signedReflection
#print axioms distribution_signedReflection
#print axioms wnorm_one_signedReflection
#print axioms kernelConvolution_massiveAdjoint_eq_signedReflection
#print axioms hasWeakType_one_one_kernelConvolution_massiveAdjointB1A2_of_primal
#print axioms hasWeakType_one_one_massiveAdjointB1A2_actual
#print axioms b1A2LowEndpointConstant_ne_top
#print axioms b1A2MassiveAdjointWeakConstant_ne_top

/- Finite-support dualization declarations, freshly rebuilt in m7. -/
#print axioms phaseDualWeight
#print axioms norm_phaseDualWeight_le
#print axioms conj_mul_phaseDualWeight
#print axioms kernelConvolution_pairing_finset
#print axioms eLpNorm_count_eq_sum_of_support
#print axioms enorm_ofReal_nonneg
#print axioms coe_sum_rpow
#print axioms finite_dual_bound_kernelConvolution
#print axioms hasStrongType_kernelConvolution_of_adjoint
#print axioms hasStrongType_kernelConvolution_massiveAdjointB1A2_of_weak_one_one'
#print axioms conjExponent_mem_Ioo_of_two_lt
#print axioms hasStrongType_kernelConvolution_massiveB1A2_two_lt_of_adjoint_weak

/- Full-range assembly declarations. -/
#print axioms b1A2RawWeakConstant
#print axioms b1A2RawWeakConstant_ne_top
#print axioms b1A2RawZeroWeakConstant_pos
#print axioms b1A2RawWeakConstant_pos
#print axioms b1A2RawWeakConstantNN
#print axioms coe_b1A2RawWeakConstantNN
#print axioms b1A2RawWeakConstantNN_pos
#print axioms hasWeakType_one_one_massiveB1A2_actual_rawNN
#print axioms hasWeakType_one_one_massiveAdjointB1A2_actual_rawNN
#print axioms hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two
#print axioms hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt
#print axioms exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite

/-- The finite witness is exactly the full nested endpoint, not a cap or a
`toReal` default. -/
example : b1A2RawWeakConstant =
    b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
      b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
      b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
      (ENNReal.ofReal (b1A2LowDenominatorL1Bound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound
        b1A2LowDenominatorSecondDerivativeBound)) := rfl

example : (b1A2RawWeakConstantNN : ℝ≥0∞) = b1A2RawWeakConstant :=
  coe_b1A2RawWeakConstantNN

/-- Concrete low-range fidelity check with its exact interpolation constant. -/
example {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) (3 / 2 : ℝ≥0∞)
      (3 / 2 : ℝ≥0∞) Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (3 / 2 : ℝ≥0∞) b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo (3 / 2 : ℝ≥0∞)) : ℝ≥0) : ℝ≥0∞) := by
  apply hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two hμ
  constructor
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-- The already known midpoint is inserted without changing its constant. -/
example {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 2 2
      Measure.count Measure.count 2 :=
  hasStrongType_two_kernelConvolution_massiveB1A2 hμ

/-- Concrete high-range fidelity check at `p=3`, including the conjugate and
interpolation-parameter dependence in the constant. -/
example {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 3 3
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent 3)
        b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent 3)) : ℝ≥0) : ℝ≥0∞) := by
  apply hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt hμ
  · norm_num
  · norm_num

/-- The all-finite-range package is downstream usable at a concrete high
exponent and returns a genuinely finite NNReal constant. -/
example {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) 3 3
      Measure.count Measure.count (C : ℝ≥0∞) := by
  apply exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite hμ
  · norm_num
  · norm_num

end SquareIce.MassiveMultiplier
