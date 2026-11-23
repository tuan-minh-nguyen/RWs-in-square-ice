import SquareIce.InfiniteVolume.StreamGradientEqMul1FinitePVector

/-!
# Raw-strong inputs for the complete finite-`p` gradient bounds

The four directionally singular rows of the two genuine stream correctors are
isolated with an arbitrary finite raw strong constant. The other four rows use
their already proved mass-independent bounds. Exact signs, face scales,
reflections, raw translations and the `PiLp` norm are retained.

These theorems are a raw-to-phase/vector interface, not a raw multiplier proof:
the `HasStrongType` premises are explicit. When the same constant is supplied
at every positive mass, the conclusion has no `64 / μ` factor and no other
mass-dependent constant.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.StreamGradientAssembly
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1FiniteP

noncomputable section

/-- Closed form of the first corrector's exact alternating-row `PiLp` budget. -/
theorem piLpCoefficientBudget_correctorOneRowConstants
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpTop : p ≠ ∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    piLpCoefficientBudget p (correctorOneRowConstants a b) =
      SquareIce.Stream.faceScale *
        (2 * (a ^ p.toReal + b ^ p.toReal)) ^ (1 / p.toReal) := by
  have hpReal : p.toReal ≠ 0 := by
    exact (ENNReal.toReal_pos hp hpTop).ne'
  have hsum : (∑ i, |correctorOneRowConstants a b i| ^ p.toReal) =
      SquareIce.Stream.faceScale ^ p.toReal *
        (2 * (a ^ p.toReal + b ^ p.toReal)) := by
    simp [correctorOneRowConstants, Fin.sum_univ_four,
      abs_mul, abs_faceScale, abs_of_nonneg ha, abs_of_nonneg hb,
      Real.mul_rpow faceScale_nonneg ha, Real.mul_rpow faceScale_nonneg hb]
    ring
  have hSpow : 0 ≤ SquareIce.Stream.faceScale ^ p.toReal :=
    Real.rpow_nonneg faceScale_nonneg _
  have hS : 0 ≤ 2 * (a ^ p.toReal + b ^ p.toReal) := by
    exact mul_nonneg (by norm_num)
      (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
  unfold piLpCoefficientBudget
  rw [hsum, Real.mul_rpow hSpow hS, ← Real.rpow_mul faceScale_nonneg]
  have hcancel : p.toReal * (1 / p.toReal) = 1 := by field_simp
  rw [hcancel, Real.rpow_one]

/-- Closed form of the second corrector's exact alternating-row `PiLp` budget. -/
theorem piLpCoefficientBudget_correctorTwoRowConstants
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpTop : p ≠ ∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    piLpCoefficientBudget p (correctorTwoRowConstants a b) =
      SquareIce.Stream.faceScale *
        (2 * (a ^ p.toReal + b ^ p.toReal)) ^ (1 / p.toReal) := by
  simpa only [correctorTwoRowConstants, correctorOneRowConstants] using
    piLpCoefficientBudget_correctorOneRowConstants p hp hpTop ha hb

/-- The literal B1A1 east row at an arbitrary supplied raw strong constant. -/
theorem norm_phaseRowOne_zero_of_rawStrong (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 0)‖ ≤
      SquareIce.Stream.faceScale * (CB1A1 : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_streamGradientKernelOne hμ 0) hraw
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelOne_zero_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- The literal B1A1 diagonal row at the same supplied raw strong constant. -/
theorem norm_phaseRowOne_two_of_rawStrong (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 2)‖ ≤
      SquareIce.Stream.faceScale * (CB1A1 : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_streamGradientKernelOne hμ 2) hraw
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelOne_two_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- The literal B2A2 diagonal row at an arbitrary supplied raw strong constant. -/
theorem norm_phaseRowTwo_one_of_rawStrong (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 1)‖ ≤
      SquareIce.Stream.faceScale * (CB2A2 : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_streamGradientKernelTwo hμ 1) hraw
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelTwo_one_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- The literal B2A2 north row at the same supplied raw strong constant. -/
theorem norm_phaseRowTwo_three_of_rawStrong (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞)) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 3)‖ ≤
      SquareIce.Stream.faceScale * (CB2A2 : ℝ) := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_streamGradientKernelTwo hμ 3) hraw
    (SquareIce.Stream.faceScale : ℂ) rawNorthFiniteP
    (streamGradientKernelTwo_three_reindex_finiteP hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- All four rows of `D u₁`: the two B1A1 rows use the supplied raw bound and
the two B2A1 rows use the existing mass-independent bound. -/
theorem phaseRowOne_matrix_bounds_of_b1A1_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞)) :
    ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ k)‖ ≤
      correctorOneRowConstants (CB1A1 : ℝ) (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) k := by
  intro k
  fin_cases k
  · simpa [correctorOneRowConstants] using
      norm_phaseRowOne_zero_of_rawStrong D p (by positivity) hμ hraw
  · simpa [correctorOneRowConstants] using norm_phaseRowOne_one_b2A1 D p hp hμ
  · simpa [correctorOneRowConstants] using
      norm_phaseRowOne_two_of_rawStrong D p (by positivity) hμ hraw
  · simpa [correctorOneRowConstants] using norm_phaseRowOne_three_b2A1 D p hp hμ

/-- All four rows of `D u₂`: the two B1A2 rows use the existing
mass-independent bound and the two B2A2 rows use the supplied raw bound. -/
theorem phaseRowTwo_matrix_bounds_of_b2A2_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞)) :
    ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ k)‖ ≤
      correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) (CB2A2 : ℝ) k := by
  intro k
  fin_cases k
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_zero_b1A2 D p hp hμ
  · simpa [correctorTwoRowConstants] using
      norm_phaseRowTwo_one_of_rawStrong D p (by positivity) hμ hraw
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_two_b1A2 D p hp hμ
  · simpa [correctorTwoRowConstants] using
      norm_phaseRowTwo_three_of_rawStrong D p (by positivity) hμ hraw

/-- Whole-`PiLp` second-corrector estimate from a raw B2A2 strong estimate. -/
theorem norm_correctorTwo_vector_of_b2A2_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞))
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorTwo D p μ ψ)‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
          (CB2A2 : ℝ)) * ‖ψ‖ :=
  norm_phaseFaceMapLp_streamCorrectorTwo_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowTwo_matrix_bounds_of_b2A2_rawStrong D p hp hμ hraw) ψ

/-- Continuous-operator form of the first-corrector raw-strong reduction. -/
theorem norm_streamFaceCorrectorOneLp_of_b1A1_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞)) :
    ‖streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (CB1A1 : ℝ)
          (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)) :=
  norm_streamFaceCorrectorOneLp_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowOne_matrix_bounds_of_b1A1_rawStrong D p hp hμ hraw)

/-- Whole-`PiLp` first-corrector estimate from a raw B1A1 strong estimate. -/
theorem norm_correctorOne_vector_of_b1A1_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞))
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorOne D p μ ψ)‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (CB1A1 : ℝ)
          (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)) * ‖ψ‖ :=
  norm_phaseFaceMapLp_streamCorrectorOne_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowOne_matrix_bounds_of_b1A1_rawStrong D p hp hμ hraw) ψ

/-- Continuous-operator form of the second-corrector raw-strong reduction. -/
theorem norm_streamFaceCorrectorTwoLp_of_b2A2_rawStrong
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞)) :
    ‖streamFaceCorrectorTwoLp D (p : ℝ≥0∞) μ‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
          (CB2A2 : ℝ)) :=
  norm_streamFaceCorrectorTwoLp_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowTwo_matrix_bounds_of_b2A2_rawStrong D p hp hμ hraw)

/-- First-corrector continuous-operator bound with the exact closed-form
finite-`p` coefficient, still conditional only on its raw B1A1 input. -/
theorem norm_streamFaceCorrectorOneLp_of_b1A1_rawStrong_closed
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB1A1 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (CB1A1 : ℝ≥0∞)) :
    ‖streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ‖ ≤
      SquareIce.Stream.faceScale *
        (2 * ((CB1A1 : ℝ) ^ (p : ℝ≥0∞).toReal +
          (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) ^ (p : ℝ≥0∞).toReal)) ^
            (1 / (p : ℝ≥0∞).toReal) := by
  rw [← piLpCoefficientBudget_correctorOneRowConstants
    (p : ℝ≥0∞) (by positivity) (by simp) (by positivity) (by positivity)]
  exact norm_streamFaceCorrectorOneLp_of_b1A1_rawStrong D p hp hμ hraw

/-- Second-corrector continuous-operator bound with the exact closed-form
finite-`p` coefficient, conditional only on its raw B2A2 input. -/
theorem norm_streamFaceCorrectorTwoLp_of_b2A2_rawStrong_closed
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {CB2A2 : ℝ≥0}
    (hraw : HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (CB2A2 : ℝ≥0∞)) :
    ‖streamFaceCorrectorTwoLp D (p : ℝ≥0∞) μ‖ ≤
      SquareIce.Stream.faceScale *
        (2 * ((b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) ^ (p : ℝ≥0∞).toReal +
          (CB2A2 : ℝ) ^ (p : ℝ≥0∞).toReal)) ^
            (1 / (p : ℝ≥0∞).toReal) := by
  rw [← piLpCoefficientBudget_correctorTwoRowConstants
    (p : ℝ≥0∞) (by positivity) (by simp) (by positivity) (by positivity)]
  exact norm_streamFaceCorrectorTwoLp_of_b2A2_rawStrong D p hp hμ hraw

end

end SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
