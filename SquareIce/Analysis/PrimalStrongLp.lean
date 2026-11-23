import SquareIce.Analysis.LowModelScaledEndpoint
import SquareIce.Analysis.FirstFamilyLpBridge

/-!
# Unconditional strong `Lᵖ` bounds below two for the primal `b₁A₂` kernel

The weak endpoint used here is the actual theorem from
`LowModelScaledEndpoint`, not a new hypothesis.  We first prove that its full
nested ENNReal constant is finite and strictly positive, and only then pass
to its NNReal representative.  Thus `toNNReal` cannot conceal an infinite or
zero weak constant.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- The exact finite constant in the actual massive `b₁A₂` weak-(1,1) theorem. -/
noncomputable def b1A2MassiveWeakConstant : ℝ≥0∞ :=
  b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
    b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
    b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
    (ENNReal.ofReal (b1A2LowDenominatorL1Bound
      b1A2LowDenominatorSecondDerivativeBound
      b1A2LowDenominatorSecondDerivativeBound
      b1A2LowDenominatorSecondDerivativeBound))

/-- Finiteness of the nested endpoint expression, with no discarded term. -/
lemma b1A2LowEndpointConstant_ne_top {cH c0 cX cY cP cD : ℝ≥0∞}
    (hH : cH ≠ ∞) (h0 : c0 ≠ ∞) (hX : cX ≠ ∞) (hY : cY ≠ ∞)
    (hP : cP ≠ ∞) (hD : cD ≠ ∞) :
    b1A2LowEndpointConstant cH c0 cX cY cP cD ≠ ∞ := by
  unfold b1A2LowEndpointConstant
  finiteness

/-- Positivity of the nested endpoint expression, with no discarded term. -/
lemma b1A2LowEndpointConstant_pos {cH c0 cX cY cP cD : ℝ≥0∞}
    (h0 : 0 < c0) : 0 < b1A2LowEndpointConstant cH c0 cX cY cP cD := by
  unfold b1A2LowEndpointConstant
  positivity

/-- The rescaled zero-model contribution is genuinely positive. -/
lemma b1A2LowModelZeroWeakConstant_pos :
    0 < b1A2LowModelZeroWeakConstant := by
  unfold b1A2LowModelZeroWeakConstant
  positivity

/-- The actual weak constant is finite before any `toNNReal` operation. -/
lemma b1A2MassiveWeakConstant_ne_top : b1A2MassiveWeakConstant ≠ ∞ := by
  apply b1A2LowEndpointConstant_ne_top
  · exact ENNReal.ofReal_ne_top
  · exact b1A2LowModelZeroWeakConstant_ne_top
  · exact ENNReal.mul_ne_top (by norm_num) b1A2LowModelZeroWeakConstant_ne_top
  · exact b1A2LowModelZeroWeakConstant_ne_top
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.ofReal_ne_top

/-- The actual weak constant is also strictly positive. -/
lemma b1A2MassiveWeakConstant_pos : 0 < b1A2MassiveWeakConstant := by
  apply b1A2LowEndpointConstant_pos
  exact b1A2LowModelZeroWeakConstant_pos

/-- The positive finite NNReal witness for the actual weak endpoint. -/
noncomputable def b1A2MassiveWeakConstantNN : ℝ≥0 :=
  b1A2MassiveWeakConstant.toNNReal

@[simp] lemma coe_b1A2MassiveWeakConstantNN :
    (b1A2MassiveWeakConstantNN : ℝ≥0∞) = b1A2MassiveWeakConstant :=
  ENNReal.coe_toNNReal b1A2MassiveWeakConstant_ne_top

lemma b1A2MassiveWeakConstantNN_pos : 0 < b1A2MassiveWeakConstantNN :=
  ENNReal.toNNReal_pos b1A2MassiveWeakConstant_pos.ne'
    b1A2MassiveWeakConstant_ne_top

/-- The original weak theorem, repackaged with its proved positive NNReal
witness and without changing its constant. -/
theorem hasWeakType_one_one_massiveB1A2_actual_nnreal {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count (b1A2MassiveWeakConstantNN : ℝ≥0∞) := by
  rw [coe_b1A2MassiveWeakConstantNN]
  exact hasWeakType_one_one_massiveB1A2_actual hμ

/-- Unconditional Marcinkiewicz strong bounds for the literal raw primal
convolution, in the general interpolation-parameter form. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_actual
    {μ : ℝ} (hμ : 0 < μ) (p t : ℝ≥0∞) (ht : t ∈ Set.Ioo 0 1)
    (hp : p⁻¹ = (1 - t) / 1 + t / 2) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p b1A2MassiveWeakConstantNN 2 1 t : ℝ≥0) :
        ℝ≥0∞) :=
  hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one hμ
    b1A2MassiveWeakConstantNN_pos p t ht hp
    (hasWeakType_one_one_massiveB1A2_actual_nnreal hμ)

/-- Actual strong `(p,p)` for every `1 < p < 2`, with the exact
`C_realInterpolation` constant and only the positive-mass hypothesis. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_actual'
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p b1A2MassiveWeakConstantNN 2 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one' hμ
    b1A2MassiveWeakConstantNN_pos hp
    (hasWeakType_one_one_massiveB1A2_actual_nnreal hμ)

end
end SquareIce.MassiveMultiplier
