import SquareIce.InfiniteVolume.GeneralPPhaseConvolutionTransference
import SquareIce.Analysis.Multipliers.B1A1B2A2FullRangeLp
import SquareIce.Analysis.Multipliers.StreamGradientB1A2VectorLp
import SquareIce.Analysis.Multipliers.StreamGradientEqMul1FinitePBudget

/-!
# Literal B1A1/B2A2 rows at finite positive `p`

The raw finite-`p` estimates based on `64 / μ` are transferred to the genuine
stationary phase action.  All four literal gradient rows retain their sign,
`faceScale`, reflection and translation.  The final operator and corrector-
entry bounds are untruncated and hold at every finite `1 < p < ∞`.

Their explicit three-branch constant depends on `μ`.  Nothing here repairs the
missing mass-uniform endpoint, replaces the B1A2/B2A1 mass-uniform bounds, or
claims the full `eq:mul1`, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- The explicit B1A1/B2A2 three-branch raw constant.  Unlike the B1A2
constant, this one visibly depends on the mass through `64 / μ`. -/
noncomputable def b1A1B2A2RawStrongConstant (p : ℝ≥0) (μ : ℝ) : ℝ≥0 :=
  if (p : ℝ≥0∞) < 2 then
    C_realInterpolation 1 2 1 2 (p : ℝ≥0∞) (rawL1ConstantNN (64 / μ)) 1 1
      (interpolationParameterOneTwo (p : ℝ≥0∞))
  else if (p : ℝ≥0∞) = 2 then 1
  else
    C_realInterpolation 1 2 1 2 (ENNReal.conjExponent (p : ℝ≥0∞))
      (rawL1ConstantNN (64 / μ)) 1 1
      (interpolationParameterOneTwo (ENNReal.conjExponent (p : ℝ≥0∞)))

/-- Literal raw B1A1 bound at its explicit mass-dependent finite-`p`
constant. -/
theorem hasStrongType_massiveB1A1_b1A1B2A2RawStrongConstant
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0} (hp : 1 < p) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (b1A1B2A2RawStrongConstant p μ : ℝ≥0∞) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  rcases lt_trichotomy (p : ℝ≥0∞) 2 with hp2 | hp2 | hp2
  · simpa only [b1A1B2A2RawStrongConstant, if_pos hp2] using
      hasStrongType_kernelConvolution_massiveB1A1_lt_two hμ ⟨hpE, hp2⟩
  · have hp2' : p = 2 := by exact_mod_cast hp2
    subst p
    norm_num [b1A1B2A2RawStrongConstant]
    exact hasStrongType_two_kernelConvolution_massiveB1A1 hμ
  · have hnlt : ¬ (p : ℝ≥0∞) < 2 := not_lt_of_ge hp2.le
    have hne : (p : ℝ≥0∞) ≠ 2 := ne_of_gt hp2
    simpa only [b1A1B2A2RawStrongConstant, if_neg hnlt, if_neg hne] using
      hasStrongType_kernelConvolution_massiveB1A1_two_lt hμ hp2 (by simp)

/-- The same explicit raw constant controls literal B2A2. -/
theorem hasStrongType_periodicB2A2_b1A1B2A2RawStrongConstant
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0} (hp : 1 < p) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (b1A1B2A2RawStrongConstant p μ : ℝ≥0∞) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  rcases lt_trichotomy (p : ℝ≥0∞) 2 with hp2 | hp2 | hp2
  · simpa only [b1A1B2A2RawStrongConstant, if_pos hp2] using
      hasStrongType_kernelConvolution_periodicB2A2_lt_two hμ ⟨hpE, hp2⟩
  · have hp2' : p = 2 := by exact_mod_cast hp2
    subst p
    norm_num [b1A1B2A2RawStrongConstant]
    exact hasStrongType_two_kernelConvolution_periodicB2A2 hμ
  · have hnlt : ¬ (p : ℝ≥0∞) < 2 := not_lt_of_ge hp2.le
    have hne : (p : ℝ≥0∞) ≠ 2 := ne_of_gt hp2
    simpa only [b1A1B2A2RawStrongConstant, if_neg hnlt, if_neg hne] using
      hasStrongType_kernelConvolution_periodicB2A2_two_lt hμ hp2 (by simp)

end

end SquareIce.MassiveMultiplier

namespace SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open Transverse DiscreteMikhlin
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

/-- Scalar multiplication, reflection and translation on raw indices. -/
def scaledReflectedRawKernelFiniteP (C : ℂ) (a : TwoIndex) (K : TwoIndex → ℂ) :
    TwoIndex → ℂ := fun k => C * K (-(k - a))

/-- Raw strong type is preserved by every such scalar/reflection/translation
change of variables at finite or infinite `p`. -/
theorem hasStrongType_scaledReflectedRawKernelFiniteP
    {p C : ℝ≥0∞} {K : TwoIndex → ℂ}
    (hraw : HasStrongType (kernelConvolution K) p p Measure.count Measure.count C)
    (A : ℂ) (a : TwoIndex) :
    HasStrongType (kernelConvolution (scaledReflectedRawKernelFiniteP A a K)) p p
      Measure.count Measure.count (‖A‖ₑ * C) := by
  have h := hasStrongType_scaledReflectedConvolution hraw A a
  have heq : kernelConvolution (scaledReflectedRawKernelFiniteP A a K) =
      scaledReflectedConvolution A a K := by
    funext f n
    exact kernelConvolution_const_mul A (fun k => K (-(k - a))) f n
  rw [heq]
  exact h

/-- Exact raw dictionary for B2A2, without an assumed kernel symmetry. -/
theorem reflectedB2A2_eq_periodicB2A2Kernel_reindexed_finiteP {μ : ℝ}
    (hμ : 0 < μ) (z : Lattice) :
    reflectedB2A2 μ z = periodicB2A2Kernel μ ((finTwoArrowEquiv ℤ).symm (-z)) := by
  change periodicKernel2 (periodicB2A2Coefficient μ)
    ((finTwoArrowEquiv ℤ).symm (-z)) = _
  exact (periodicB2A2Kernel_eq_periodicKernel2 hμ _).symm

/-- North displacement in raw coordinates. -/
def rawNorthFiniteP : TwoIndex := ![0, 1]

lemma neg_sub_rawNorthFiniteP_reindex (n : TwoIndex) :
    -(finTwoArrowEquiv ℤ n - step 1) =
      finTwoArrowEquiv ℤ (-(n - rawNorthFiniteP)) := by
  apply Prod.ext <;>
    simp [step, rawNorthFiniteP, finTwoArrowEquiv, piFinTwoEquiv,
      Matrix.vecHead, Matrix.vecTail]

/-- Literal B1A1 row zero: negative face normalization and east translate. -/
lemma streamGradientKernelOne_zero_reindex_finiteP {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    streamGradientKernelOne μ 0 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        massiveB1A1Kernel μ (-(n - rawStepZero)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0) (reflectedB1A1 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB1A1_eq_massiveB1A1Kernel_reindexed hμ,
    neg_sub_stepZero_reindex, Equiv.symm_apply_apply]

/-- Literal B1A1 row two: positive face normalization and diagonal translate. -/
lemma streamGradientKernelOne_two_reindex_finiteP {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    streamGradientKernelOne μ 2 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        massiveB1A1Kernel μ (-(n - rawStepZeroOne)) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB1A1 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB1A1_eq_massiveB1A1Kernel_reindexed hμ,
    neg_sub_stepZeroOne_reindex, Equiv.symm_apply_apply]

/-- Literal B2A2 row one: negative face normalization and diagonal translate. -/
lemma streamGradientKernelTwo_one_reindex_finiteP {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    streamGradientKernelTwo μ 1 (finTwoArrowEquiv ℤ n) =
      -(SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel μ (-(n - rawStepZeroOne)) := by
  change -(SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 0 + step 1) (reflectedB2A2 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_eq_periodicB2A2Kernel_reindexed_finiteP hμ,
    neg_sub_stepZeroOne_reindex, Equiv.symm_apply_apply]

/-- Literal B2A2 row three: positive face normalization and north translate. -/
lemma streamGradientKernelTwo_three_reindex_finiteP {μ : ℝ} (hμ : 0 < μ)
    (n : TwoIndex) :
    streamGradientKernelTwo μ 3 (finTwoArrowEquiv ℤ n) =
      (SquareIce.Stream.faceScale : ℂ) *
        periodicB2A2Kernel μ (-(n - rawNorthFiniteP)) := by
  change (SquareIce.Stream.faceScale : ℂ) *
    MassiveHeat.translatedCoefficient (step 1) (reflectedB2A2 μ)
      (finTwoArrowEquiv ℤ n) = _
  unfold MassiveHeat.translatedCoefficient
  rw [reflectedB2A2_eq_periodicB2A2Kernel_reindexed_finiteP hμ,
    neg_sub_rawNorthFiniteP_reindex, Equiv.symm_apply_apply]

/-- Reindexing a summable lattice row to raw indices preserves summability. -/
lemma summable_raw_row_finiteP {KLat : Lattice → ℂ} (hK : Summable KLat) :
    Summable (fun n : TwoIndex => KLat (finTwoArrowEquiv ℤ n)) :=
  (finTwoArrowEquiv ℤ).summable_iff.mpr hK

/-- A scaled/reflected/translated raw estimate transfers directly to the actual
untruncated phase lattice operator. -/
theorem norm_phaseRow_of_scaledReflectedRaw (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {KLat : Lattice → ℂ}
    (hKLat : Summable KLat) {K : TwoIndex → ℂ} {CRaw : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (CRaw : ℝ≥0∞)) (A : ℂ) (a : TwoIndex)
    (hrepr : ∀ n, KLat (finTwoArrowEquiv ℤ n) = A * K (-(n - a))) :
    ‖convolutionOperator D (p : ℝ≥0∞) KLat‖ ≤
      ((‖A‖₊ * CRaw : ℝ≥0) : ℝ) := by
  have hstrong := hasStrongType_scaledReflectedRawKernelFiniteP hraw A a
  have heq : (fun n : TwoIndex => KLat (finTwoArrowEquiv ℤ n)) =
      scaledReflectedRawKernelFiniteP A a K := by
    funext n
    exact hrepr n
  rw [← heq] at hstrong
  have hrow : HasStrongType
      (kernelConvolution (fun n : TwoIndex => KLat (finTwoArrowEquiv ℤ n))) p p
      Measure.count Measure.count ((‖A‖₊ * CRaw : ℝ≥0) : ℝ≥0∞) := by
    simpa only [← enorm_eq_nnnorm, ENNReal.coe_mul] using hstrong
  exact norm_convolutionOperator_le_of_rawStrong D p hp
    (summable_raw_row_finiteP hKLat) hrow KLat (fun z => by simp)

/-- **Actual untruncated B1A1 east row at every finite `1 < p <∞`.** -/
theorem norm_phaseRowOne_zero (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 0)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelOne hμ 0)
    (hasStrongType_massiveB1A1_b1A1B2A2RawStrongConstant hμ hp)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelOne_zero_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- Actual untruncated B1A1 diagonal row. -/
theorem norm_phaseRowOne_two (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 2)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelOne hμ 2)
    (hasStrongType_massiveB1A1_b1A1B2A2RawStrongConstant hμ hp)
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelOne_two_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- Actual untruncated B2A2 diagonal row. -/
theorem norm_phaseRowTwo_one (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 1)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelTwo hμ 1)
    (hasStrongType_periodicB2A2_b1A1B2A2RawStrongConstant hμ hp)
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelTwo_one_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- Actual untruncated B2A2 north row. -/
theorem norm_phaseRowTwo_three (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 3)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelTwo hμ 3)
    (hasStrongType_periodicB2A2_b1A1B2A2RawStrongConstant hμ hp)
    (SquareIce.Stream.faceScale : ℂ) rawNorthFiniteP
    (streamGradientKernelTwo_three_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- Actual first-corrector east entry at finite positive `p`. -/
theorem norm_componentOne_zero (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseComponentLp D p 0 (streamCorrectorOne D p μ v)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D p hμ]
  exact (convolutionOperator D p (streamGradientKernelOne μ 0)).le_of_opNorm_le
    (norm_phaseRowOne_zero D p hp hμ) v

/-- Actual first-corrector southwest entry at finite positive `p`. -/
theorem norm_componentOne_two (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseComponentLp D p 2 (streamCorrectorOne D p μ v)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorOne D p hμ]
  exact (convolutionOperator D p (streamGradientKernelOne μ 2)).le_of_opNorm_le
    (norm_phaseRowOne_two D p hp hμ) v

/-- Actual second-corrector southwest entry at finite positive `p`. -/
theorem norm_componentTwo_one (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseComponentLp D p 1 (streamCorrectorTwo D p μ v)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  exact (convolutionOperator D p (streamGradientKernelTwo μ 1)).le_of_opNorm_le
    (norm_phaseRowTwo_one D p hp hμ) v

/-- Actual second-corrector north entry at finite positive `p`. -/
theorem norm_componentTwo_three (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseComponentLp D p 3 (streamCorrectorTwo D p μ v)‖ ≤
      SquareIce.Stream.faceScale * (b1A1B2A2RawStrongConstant p μ : ℝ) * ‖v‖ := by
  rw [← ContinuousLinearMap.comp_apply, phaseComponentLp_comp_streamCorrectorTwo D p hμ]
  exact (convolutionOperator D p (streamGradientKernelTwo μ 3)).le_of_opNorm_le
    (norm_phaseRowTwo_three D p hp hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
