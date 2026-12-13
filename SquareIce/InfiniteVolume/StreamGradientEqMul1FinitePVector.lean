import SquareIce.InfiniteVolume.FirstDiagonalFinitePPhaseRows
import SquareIce.Analysis.Multipliers.StreamGradientB2A1VectorLp

/-!
# Mixed finite-`p` vector assembly for the stream correctors

The B1A1/B2A2 rows carry the explicit mass-dependent raw interpolation
constant proved elsewhere.  The two B1A2 rows of `D u₂` use the separate
mass-independent raw B1A2 constant and the same new untruncated action
transference.  The resulting second-corrector estimate is a genuine whole
`PiLp p` bound at every finite `1 < p < ∞`; it still carries `64 / μ` through
the B2A2 channel and is therefore not the mass-uniform `eq:mul1` theorem.

For `D u₁`, the two B2A1 row bounds are first isolated as exact hypotheses.
They are then instantiated from the accepted raw B2A1 row bounds using the
same generic action transference. Both corrector estimates are consequently
unconditional at each fixed mass. No `thm:main` or `qip` claim is made.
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

/-- Actual B2A1 diagonal row of `D u₁`, using the accepted raw coordinate-swap
bound and the new generic untruncated action transference. -/
theorem norm_phaseRowOne_one_b2A1 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 1)‖ ≤
      SquareIce.Stream.faceScale * (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelOne hμ 1)
    (hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant hμ hpE (by simp))
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZeroOne
    (streamGradientKernelOne_one_reindex hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- Actual B2A1 north row of `D u₁`, with the same mass-independent constant. -/
theorem norm_phaseRowOne_three_b2A1 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 3)‖ ≤
      SquareIce.Stream.faceScale * (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelOne hμ 3)
    (hasStrongType_kernelConvolution_periodicB2A1_rawStrongConstant hμ hpE (by simp))
    (SquareIce.Stream.faceScale : ℂ) rawStepOne
    (streamGradientKernelOne_three_reindex hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- Actual B1A2 row zero of `D u₂`, at the mass-independent three-branch raw
B1A2 constant after literal reflection, scaling and translation. -/
theorem norm_phaseRowTwo_zero_b1A2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 0)‖ ≤
      SquareIce.Stream.faceScale * (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelTwo hμ 0)
    (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hpE (by simp))
    (-(SquareIce.Stream.faceScale : ℂ)) rawStepZero
    (streamGradientKernelTwo_zero_reindex hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, norm_neg, complex_norm_faceScale] using h

/-- Actual B1A2 row two of `D u₂` at the same raw B1A2 constant. -/
theorem norm_phaseRowTwo_two_b1A2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ 2)‖ ≤
      SquareIce.Stream.faceScale * (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  have h := norm_phaseRow_of_scaledReflectedRaw D p (by positivity)
    (summable_streamGradientKernelTwo hμ 2)
    (hasStrongType_kernelConvolution_massiveB1A2_rawStrongConstant hμ hpE (by simp))
    (SquareIce.Stream.faceScale : ℂ) rawStepZeroOne
    (streamGradientKernelTwo_two_reindex hμ)
  simpa only [coe_nnnorm, NNReal.coe_mul, complex_norm_faceScale] using h

/-- The complete four-row input matrix for the second finite-`p` vector
budget.  Rows zero/two are B1A2, rows one/three are B2A2. -/
theorem phaseRowTwo_matrix_bounds (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ k)‖ ≤
      correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
        (b1A1B2A2RawStrongConstant p μ : ℝ) k := by
  intro k
  fin_cases k
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_zero_b1A2 D p hp hμ
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_one D p hp hμ
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_two_b1A2 D p hp hμ
  · simpa [correctorTwoRowConstants] using norm_phaseRowTwo_three D p hp hμ

/-- **Actual whole-`PiLp p` second-corrector bound at every finite positive
`p`.**  Mass dependence is exactly the displayed B2A2 interpolation constant;
there is no mass-uniform conclusion. -/
theorem norm_correctorTwo_vector_finiteP (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorTwo D p μ ψ)‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
          (b1A1B2A2RawStrongConstant p μ : ℝ)) * ‖ψ‖ :=
  norm_phaseFaceMapLp_streamCorrectorTwo_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowTwo_matrix_bounds D p hp hμ) ψ

/-- Continuous-operator form of the actual second finite-`p` vector bound. -/
theorem norm_streamFaceCorrectorTwoLp_finiteP (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorTwoLp D (p : ℝ≥0∞) μ‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorTwoRowConstants (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
          (b1A1B2A2RawStrongConstant p μ : ℝ)) :=
  norm_streamFaceCorrectorTwoLp_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ (phaseRowTwo_matrix_bounds D p hp hμ)

/-- Whole first-corrector budget conditional on precisely its two B2A1 row
bounds.  These are the only row hypotheses; the B1A1 rows are supplied by the
new finite-`p` action estimates above. -/
theorem norm_correctorOne_vector_of_b2A1_rows (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {cB2A1 : ℝ}
    (hone : ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 1)‖ ≤
      SquareIce.Stream.faceScale * cB2A1)
    (hthree : ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 3)‖ ≤
      SquareIce.Stream.faceScale * cB2A1)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorOne D p μ ψ)‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (b1A1B2A2RawStrongConstant p μ : ℝ) cB2A1) *
          ‖ψ‖ := by
  apply norm_phaseFaceMapLp_streamCorrectorOne_of_row_bounds D (p : ℝ≥0∞) (by simp)
    hμ _ ψ
  intro k
  fin_cases k
  · simpa [correctorOneRowConstants] using norm_phaseRowOne_zero D p hp hμ
  · simpa [correctorOneRowConstants] using hone
  · simpa [correctorOneRowConstants] using norm_phaseRowOne_two D p hp hμ
  · simpa [correctorOneRowConstants] using hthree

/-- Operator-norm form of the same first-corrector reduction. -/
theorem norm_streamFaceCorrectorOneLp_of_b2A1_rows (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    {cB2A1 : ℝ}
    (hone : ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 1)‖ ≤
      SquareIce.Stream.faceScale * cB2A1)
    (hthree : ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ 3)‖ ≤
      SquareIce.Stream.faceScale * cB2A1) :
    ‖streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (b1A1B2A2RawStrongConstant p μ : ℝ) cB2A1) := by
  have hrow : ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ k)‖ ≤
      correctorOneRowConstants (b1A1B2A2RawStrongConstant p μ : ℝ) cB2A1 k := by
    intro k
    fin_cases k
    · simpa [correctorOneRowConstants] using norm_phaseRowOne_zero D p hp hμ
    · simpa [correctorOneRowConstants] using hone
    · simpa [correctorOneRowConstants] using norm_phaseRowOne_two D p hp hμ
    · simpa [correctorOneRowConstants] using hthree
  exact norm_streamFaceCorrectorOneLp_of_row_bounds D (p : ℝ≥0∞) (by simp) hμ hrow

/-- Actual whole-`PiLp p` first-corrector estimate.  The B2A1 input is now
instantiated by the preceding two row bounds; the only mass-dependent factor
is the explicit B1A1 interpolation constant. -/
theorem norm_correctorOne_vector_finiteP (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorOne D p μ ψ)‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (b1A1B2A2RawStrongConstant p μ : ℝ)
          (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)) * ‖ψ‖ := by
  exact norm_correctorOne_vector_of_b2A1_rows D p hp hμ
    (norm_phaseRowOne_one_b2A1 D p hp hμ)
    (norm_phaseRowOne_three_b2A1 D p hp hμ) ψ

/-- Continuous-operator form of the actual first finite-`p` vector bound. -/
theorem norm_streamFaceCorrectorOneLp_finiteP (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ‖ ≤
      piLpCoefficientBudget (p : ℝ≥0∞)
        (correctorOneRowConstants (b1A1B2A2RawStrongConstant p μ : ℝ)
          (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)) := by
  exact norm_streamFaceCorrectorOneLp_of_b2A1_rows D p hp hμ
    (norm_phaseRowOne_one_b2A1 D p hp hμ)
    (norm_phaseRowOne_three_b2A1 D p hp hμ)

end

end SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
