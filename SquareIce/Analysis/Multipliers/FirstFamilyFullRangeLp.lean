import SquareIce.Analysis.Multipliers.FirstFamilyStrongLpDual
import SquareIce.Analysis.Multipliers.FirstFamilyAdjointWeakOneOne

/-!
# Full finite-exponent strong bounds for the raw `b₁A₂` convolution

The low range uses the actual weak endpoint and Marcinkiewicz interpolation;
the high range uses the actual adjoint weak endpoint, adjoint interpolation,
and the finite-output-support duality argument.  The middle point is the
proved strong `(2,2)` estimate.  Constants in each range remain completely
explicit.  This is a theorem on `TwoIndex` counting measure, not transference
to a stationary action and not the full vector statement `eq:mul1`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- The full nested weak constant, shared by the primal and adjoint actual
endpoint theorems.  It is separately named here so that the primal and
adjoint support modules can be imported together without duplicate helper
names. -/
noncomputable def b1A2RawWeakConstant : ℝ≥0∞ :=
  b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
    b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
    b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
    (ENNReal.ofReal (b1A2LowDenominatorL1Bound
      b1A2LowDenominatorSecondDerivativeBound
      b1A2LowDenominatorSecondDerivativeBound
      b1A2LowDenominatorSecondDerivativeBound))

lemma b1A2RawWeakConstant_ne_top : b1A2RawWeakConstant ≠ ∞ :=
  b1A2MassiveAdjointWeakConstant_ne_top

lemma b1A2RawZeroWeakConstant_pos : 0 < b1A2LowModelZeroWeakConstant := by
  unfold b1A2LowModelZeroWeakConstant
  positivity

lemma b1A2RawWeakConstant_pos : 0 < b1A2RawWeakConstant := by
  unfold b1A2RawWeakConstant b1A2LowEndpointConstant
  have h := b1A2RawZeroWeakConstant_pos
  positivity

/-- Positive finite NNReal witness; finiteness is established before
`toNNReal`, so no infinite endpoint can turn into a trivial constant. -/
noncomputable def b1A2RawWeakConstantNN : ℝ≥0 :=
  b1A2RawWeakConstant.toNNReal

@[simp] lemma coe_b1A2RawWeakConstantNN :
    (b1A2RawWeakConstantNN : ℝ≥0∞) = b1A2RawWeakConstant :=
  ENNReal.coe_toNNReal b1A2RawWeakConstant_ne_top

lemma b1A2RawWeakConstantNN_pos : 0 < b1A2RawWeakConstantNN :=
  ENNReal.toNNReal_pos b1A2RawWeakConstant_pos.ne'
    b1A2RawWeakConstant_ne_top

lemma hasWeakType_one_one_massiveB1A2_actual_rawNN {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count (b1A2RawWeakConstantNN : ℝ≥0∞) := by
  rw [coe_b1A2RawWeakConstantNN]
  exact hasWeakType_one_one_massiveB1A2_actual hμ

lemma hasWeakType_one_one_massiveAdjointB1A2_actual_rawNN {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count (b1A2RawWeakConstantNN : ℝ≥0∞) := by
  rw [coe_b1A2RawWeakConstantNN]
  exact hasWeakType_one_one_massiveAdjointB1A2_actual hμ

/-- Actual primal bound for every exponent strictly between one and two,
with the unmodified real-interpolation constant. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_massiveB1A2_of_weak_one_one' hμ
    b1A2RawWeakConstantNN_pos hp
    (hasWeakType_one_one_massiveB1A2_actual_rawNN hμ)

/-- Actual primal bound for every finite exponent strictly above two.  The
constant is the adjoint interpolation constant evaluated at the literal
`ENNReal.conjExponent p`. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        b1A2RawWeakConstantNN 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_massiveB1A2_two_lt_of_adjoint_weak hμ
    b1A2RawWeakConstantNN_pos hp hpTop
    (hasWeakType_one_one_massiveAdjointB1A2_actual_rawNN hμ)

/-- All three regimes, packaged without hiding the finite constant.  The
explicit constants for the two non-middle branches are the preceding two
theorems; at `p=2` the constant is `2`. -/
theorem exists_hasStrongType_kernelConvolution_massiveB1A2_actual_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count (C : ℝ≥0∞) := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact ⟨C_realInterpolation 1 2 1 2 p b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo p),
      hasStrongType_kernelConvolution_massiveB1A2_actual_lt_two hμ ⟨hp, hp2⟩⟩
  · exact ⟨2, hasStrongType_two_kernelConvolution_massiveB1A2 hμ⟩
  · exact ⟨C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
      b1A2RawWeakConstantNN 2 1
      (interpolationParameterOneTwo (ENNReal.conjExponent p)),
      hasStrongType_kernelConvolution_massiveB1A2_actual_two_lt hμ hp2 hpTop⟩

end
end SquareIce.MassiveMultiplier
