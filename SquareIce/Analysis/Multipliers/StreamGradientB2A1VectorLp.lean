import SquareIce.Analysis.Multipliers.StreamGradientB1A2VectorLp
import SquareIce.Analysis.Multipliers.B2A1FullRangeLp

/-!
# Raw strong `Lᵖ` bounds for the two `b₂A₁` rows of `D u₁`

Rows one and three of the literal first-corrector gradient kernel are signed,
translated reflections of the actual raw `b₂A₁` coefficient.  We transfer the
raw full finite-exponent estimate through exactly those changes of variables.
The common explicit constant is the already established `b₁A₂` constant: the
coordinate-swap theorem for `b₂A₁` preserves it without any additional factor.

All estimates below are for raw convolution on `Lattice` with counting
measure.  Nothing here is a stationary-action/transference estimate.  The
unassembled rows zero and two of `streamGradientKernelOne` use `b₁A₁`; rows one
and three of `streamGradientKernelTwo` use `b₂A₂` and are also not covered.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier.StreamGradientAssembly

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier

noncomputable section

/-- The raw `b₂A₁` bound with the same explicit mass-independent constant as
`b₁A₂`.  Coordinate exchange contributes no factor. -/
theorem hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (periodicB2A1Kernel μ)) p p
      Measure.count Measure.count (b1A2RawStrongConstant p : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_periodicB2A1_of_b1A2 hμ
    (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hp hpTop)

/-- The north unit displacement on the raw `TwoIndex` lattice. -/
def rawStepOne : TwoIndex := ![0, 1]

lemma neg_sub_stepOne_reindex (n : TwoIndex) :
    -(finTwoArrowEquiv ℤ n - step 1) =
      finTwoArrowEquiv ℤ (-(n - rawStepOne)) := by
  apply Prod.ext <;>
    simp [step, rawStepOne, finTwoArrowEquiv, piFinTwoEquiv,
      Matrix.vecHead, Matrix.vecTail]

/-- Row one of the literal first-corrector gradient is the negatively scaled
`(1,1)`-translate of the reflected raw `b₂A₁` kernel. -/
lemma streamGradientKernelOne_one_eq_raw {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelOne μ 1 z = -(SquareIce.Stream.faceScale : ℂ) *
      periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm
        (-(z - (step 0 + step 1)))) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB2A1 μ) z = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A1_eq_raw_reindexed hμ]

/-- Row three has the positive sign and the north displacement `(0,1)`. -/
lemma streamGradientKernelOne_three_eq_raw {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    streamGradientKernelOne μ 3 z = (SquareIce.Stream.faceScale : ℂ) *
      periodicB2A1Kernel μ ((finTwoArrowEquiv ℤ).symm (-(z - step 1))) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 1) (reflectedB2A1 μ) z = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A1_eq_raw_reindexed hμ]

lemma streamGradientKernelOne_one_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelOne μ 1 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        periodicB2A1Kernel μ (-(n - rawStepZeroOne)) := by
  rw [streamGradientKernelOne_one_eq_raw hμ, neg_sub_stepZeroOne_reindex,
    Equiv.symm_apply_apply]

lemma streamGradientKernelOne_three_reindex {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    streamGradientKernelOne μ 3 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        periodicB2A1Kernel μ (-(n - rawStepOne)) := by
  rw [streamGradientKernelOne_three_eq_raw hμ, neg_sub_stepOne_reindex,
    Equiv.symm_apply_apply]

/-- Explicit mass-independent strong bound for literal row one of `D u₁`.
The only mass hypothesis is positivity; the constant depends on `p` alone. -/
theorem hasStrongType_streamGradientKernelOne_one_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (latticeKernelConvolution (streamGradientKernelOne μ 1)) p p
      Measure.count Measure.count
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne (streamGradientKernelOne μ 1)
      (hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant hμ hp hpTop)
      (streamGradientKernelOne_one_reindex hμ)

/-- The corresponding explicit bound for literal row three of `D u₁`. -/
theorem hasStrongType_streamGradientKernelOne_three_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (latticeKernelConvolution (streamGradientKernelOne μ 3)) p p
      Measure.count Measure.count
      ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ENNReal.coe_mul, ← enorm_eq_nnnorm] using
    hasStrongType_latticeKernelConvolution_of_reindex
      (SquareIce.Stream.faceScale : ℂ) rawStepOne (streamGradientKernelOne μ 3)
      (hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant hμ hp hpTop)
      (streamGradientKernelOne_three_reindex hμ)

/-- The two newly assembled `b₂A₁` rows have the exact summed raw budget
`2 * faceScale * b1A2RawStrongConstant p`. -/
theorem streamGradientKernelOne_b2A1_rows_strong_budget_explicit
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    (f : Lattice → ℂ) (hf : MemLp f p Measure.count) :
    eLpNorm (latticeKernelConvolution (streamGradientKernelOne μ 1) f)
        p Measure.count +
      eLpNorm (latticeKernelConvolution (streamGradientKernelOne μ 3) f)
        p Measure.count ≤
      ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
        eLpNorm f p Measure.count := by
  have hone := hasStrongType_streamGradientKernelOne_one_all_finite hμ hp hpTop f hf
  have hthree := hasStrongType_streamGradientKernelOne_three_all_finite hμ hp hpTop f hf
  calc
    eLpNorm (latticeKernelConvolution (streamGradientKernelOne μ 1) f) p Measure.count +
        eLpNorm (latticeKernelConvolution (streamGradientKernelOne μ 3) f) p Measure.count ≤
      ((‖-(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count +
        ((‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := add_le_add hone.2 hthree.2
    _ = ((2 * ‖(SquareIce.Stream.faceScale : ℂ)‖₊ * b1A2RawStrongConstant p : ℝ≥0) : ℝ≥0∞) *
          eLpNorm f p Measure.count := by
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, nnnorm_neg]
      ring

end
end SquareIce.MassiveMultiplier.StreamGradientAssembly
