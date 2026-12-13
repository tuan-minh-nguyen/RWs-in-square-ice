import SquareIce.InfiniteVolume.StreamGradientEqMul1RawStrongVector
import SquareIce.Analysis.Multipliers.B1A1MassUniformLpFromSwap

/-!
# Mass-uniform finite-`p` gradient-vector `eq:mul1`

All eight literal gradient rows are now instantiated from mass-independent
raw strong estimates. The two directionally singular channels B1A1 and B2A2
share the same three-branch constant, and B1A2/B2A1 use their established
coordinate-swap constant. The genuine untruncated stationary phase-action
operators and both whole four-face `PiLp` vectors therefore have one explicit
constant depending only on the finite exponent.

There is no `64 / μ` factor. This is the `eq:mul1` gradient estimate for the
two stream correctors, not the scalar corrector `eq:mul2`, `thm:main`, or `qip`.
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

/-- The common mass-independent constant for both four-face correctors.
The two displayed raw constants are respectively the shared B1A1/B2A2
constant and the shared B1A2/B2A1 constant. -/
noncomputable def streamGradientMassUniformConstant (p : ℝ≥0∞) : ℝ :=
  SquareIce.Stream.faceScale *
    (2 * ((periodicB2A2MassUniformStrongConstant p : ℝ) ^ p.toReal +
      (b1A2RawStrongConstant p : ℝ) ^ p.toReal)) ^ (1 / p.toReal)

lemma streamGradientMassUniformConstant_nonneg (p : ℝ≥0∞) :
    0 ≤ streamGradientMassUniformConstant p := by
  unfold streamGradientMassUniformConstant
  exact mul_nonneg faceScale_nonneg (Real.rpow_nonneg (by positivity) _)

/-- All four actual first-corrector phase rows at the mass-uniform constants. -/
theorem phaseRowOne_matrix_bounds_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelOne μ k)‖ ≤
      correctorOneRowConstants
        (periodicB2A2MassUniformStrongConstant (p : ℝ≥0∞) : ℝ)
        (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ) k := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  exact phaseRowOne_matrix_bounds_of_b1A1_rawStrong D p hp hμ
    (hasStrongType_kernelConvolution_massiveB1A1_mass_uniform_all_finite
      hμ hpE (by simp))

/-- All four actual second-corrector phase rows at the same two constants. -/
theorem phaseRowTwo_matrix_bounds_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ∀ k, ‖convolutionOperator D (p : ℝ≥0∞) (streamGradientKernelTwo μ k)‖ ≤
      correctorTwoRowConstants
        (b1A2RawStrongConstant (p : ℝ≥0∞) : ℝ)
        (periodicB2A2MassUniformStrongConstant (p : ℝ≥0∞) : ℝ) k := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  exact phaseRowTwo_matrix_bounds_of_b2A2_rawStrong D p hp hμ
    (hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite
      hμ hpE (by simp))

/-- **Unconditional mass-uniform continuous-operator `eq:mul1` bound for the
first genuine stream corrector, at every finite `1 < p < ∞`.** -/
theorem norm_streamFaceCorrectorOneLp_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ‖ ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  simpa only [streamGradientMassUniformConstant] using
    norm_streamFaceCorrectorOneLp_of_b1A1_rawStrong_closed D p hp hμ
      (hasStrongType_kernelConvolution_massiveB1A1_mass_uniform_all_finite
        hμ hpE (by simp))

/-- **Unconditional mass-uniform continuous-operator `eq:mul1` bound for the
second genuine stream corrector, with the same exponent-only constant.** -/
theorem norm_streamFaceCorrectorTwoLp_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorTwoLp D (p : ℝ≥0∞) μ‖ ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) := by
  have hpE : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp
  simpa only [streamGradientMassUniformConstant, add_comm] using
    norm_streamFaceCorrectorTwoLp_of_b2A2_rawStrong_closed D p hp hμ
      (hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite
        hμ hpE (by simp))

/-- Pointwise whole-`PiLp` first-corrector estimate at the common constant. -/
theorem norm_correctorOne_vector_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorOne D p μ ψ)‖ ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) * ‖ψ‖ := by
  simpa only [streamFaceCorrectorOneLp_apply] using
    (streamFaceCorrectorOneLp D (p : ℝ≥0∞) μ).le_of_opNorm_le
      (norm_streamFaceCorrectorOneLp_massUniform D p hp hμ) ψ

/-- Pointwise whole-`PiLp` second-corrector estimate at the common constant. -/
theorem norm_correctorTwo_vector_massUniform
    (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖phaseFaceMapLp D (p : ℝ≥0∞) (streamCorrectorTwo D p μ ψ)‖ ≤
      streamGradientMassUniformConstant (p : ℝ≥0∞) * ‖ψ‖ := by
  simpa only [streamFaceCorrectorTwoLp_apply] using
    (streamFaceCorrectorTwoLp D (p : ℝ≥0∞) μ).le_of_opNorm_le
      (norm_streamFaceCorrectorTwoLp_massUniform D p hp hμ) ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
