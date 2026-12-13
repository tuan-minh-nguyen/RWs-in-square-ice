import SquareIce.Analysis.Multipliers.StreamGradientEqMul1L2Assembly
import SquareIce.Analysis.MassiveResponse.MassiveCorrectorL2EnergyBudget
import SquareIce.Analysis.Multipliers.StreamGradientPhaseCorrectorL2
import SquareIce.InfiniteVolume.StreamGradientB1A1B2A2PhaseL2

/-!
# Completed genuine `L²` assembly of the stream-gradient multiplier estimate

The four B1A1/B2A2 rows have actual phase-action constant `faceScale`, and the
four B1A2/B2A1 rows have actual phase-action constant `2 * faceScale`.  These
untruncated row estimates are assembled with the exact `PiLp 2` identity.

For every supplied `StationaryModel`, positive mass and input `ψ`, both actual
four-face corrector norms are at most `sqrt 5 * ‖ψ‖`.  Equivalently, each mass-
scaled scalar corrector satisfies the separate energy estimate with constant
four proved in `MassiveCorrectorL2EnergyBudget`.  The face result is the `p = 2`
case of the paper's `eq:mul1`, and the scalar result is the `p = 2` case of
`eq:mul2`.  Nothing here asserts the full finite-`p` range, `thm:main`, or
`qip`.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented.RowTransferenceL2
open SquareIce.InfiniteVolume.PhaseAugmented.CorrectorL2

noncomputable section

/-- **Unconditional actual `L²` `eq:mul1`, first corrector.**  The exact row
budget is `faceScale * ![1,2,1,2]`; its squared sum is five. -/
theorem norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorOne D 2 μ ψ)‖ ≤
      Real.sqrt 5 * ‖ψ‖ := by
  apply norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five_of_row_bounds D hμ
  intro k
  fin_cases k
  · simpa [scaledRawL2Budget, rawL2BudgetOne] using
      norm_convolutionOperator_streamGradientKernelOne_zero D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetOne, mul_comm] using
      norm_convolutionOperator_streamGradientOne_one_L2 D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetOne] using
      norm_convolutionOperator_streamGradientKernelOne_two D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetOne, mul_comm] using
      norm_convolutionOperator_streamGradientOne_three_L2 D hμ

/-- **Unconditional actual `L²` `eq:mul1`, second corrector.**  The exact row
budget is `faceScale * ![2,1,2,1]`, again with squared sum five. -/
theorem norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : Lp ℂ 2 (law D)) :
    ‖phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      Real.sqrt 5 * ‖ψ‖ := by
  apply norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five_of_row_bounds D hμ
  intro k
  fin_cases k
  · simpa [scaledRawL2Budget, rawL2BudgetTwo, mul_comm] using
      norm_convolutionOperator_streamGradientTwo_zero_L2 D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetTwo] using
      norm_convolutionOperator_streamGradientKernelTwo_one D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetTwo, mul_comm] using
      norm_convolutionOperator_streamGradientTwo_two_L2 D hμ
  · simpa [scaledRawL2Budget, rawL2BudgetTwo] using
      norm_convolutionOperator_streamGradientKernelTwo_three D hμ

/-- Hilbert-space notation form of the first actual `sqrt 5` estimate. -/
theorem norm_phaseFaceMap_streamCorrectorOne_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ)‖ ≤ Real.sqrt 5 * ‖ψ‖ := by
  simpa only [phaseFaceMapLp_two] using
    norm_phaseFaceMapLp_streamCorrectorOne_two_le_sqrt_five D hμ ψ

/-- Hilbert-space notation form of the second actual `sqrt 5` estimate. -/
theorem norm_phaseFaceMap_streamCorrectorTwo_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)‖ ≤ Real.sqrt 5 * ‖ψ‖ := by
  simpa only [phaseFaceMapLp_two] using
    norm_phaseFaceMapLp_streamCorrectorTwo_two_le_sqrt_five D hμ ψ

/-- Squared form of the first exact vector budget. -/
theorem norm_phaseFaceMap_streamCorrectorOne_sq_le_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ)‖ ^ 2 ≤ 5 * ‖ψ‖ ^ 2 := by
  have h := norm_phaseFaceMap_streamCorrectorOne_le_sqrt_five D hμ ψ
  have hs : ‖phaseFaceMap D (streamCorrectorOne D 2 μ ψ)‖ ^ 2 ≤
      (Real.sqrt 5 * ‖ψ‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 h
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hs
  exact hs

/-- Squared form of the second exact vector budget. -/
theorem norm_phaseFaceMap_streamCorrectorTwo_sq_le_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)‖ ^ 2 ≤ 5 * ‖ψ‖ ^ 2 := by
  have h := norm_phaseFaceMap_streamCorrectorTwo_le_sqrt_five D hμ ψ
  have hs : ‖phaseFaceMap D (streamCorrectorTwo D 2 μ ψ)‖ ^ 2 ≤
      (Real.sqrt 5 * ‖ψ‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 h
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hs
  exact hs

/-- The full first face-gradient corrector as one continuous linear map. -/
noncomputable def streamFaceCorrectorOneL2 (D : StationaryModel) (μ : ℝ) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (phaseFaceMap D).comp (streamCorrectorOne D 2 μ)

/-- The full second face-gradient corrector as one continuous linear map. -/
noncomputable def streamFaceCorrectorTwoL2 (D : StationaryModel) (μ : ℝ) :
    phaseH D →L[ℂ] PiLp 2 (fun _ : Fin 4 => phaseH D) :=
  (phaseFaceMap D).comp (streamCorrectorTwo D 2 μ)

@[simp] lemma streamFaceCorrectorOneL2_apply (D : StationaryModel) (μ : ℝ)
    (ψ : phaseH D) :
    streamFaceCorrectorOneL2 D μ ψ = phaseFaceMap D (streamCorrectorOne D 2 μ ψ) := rfl

@[simp] lemma streamFaceCorrectorTwoL2_apply (D : StationaryModel) (μ : ℝ)
    (ψ : phaseH D) :
    streamFaceCorrectorTwoL2 D μ ψ = phaseFaceMap D (streamCorrectorTwo D 2 μ ψ) := rfl

/-- Operator-norm form of the actual first `L²` `eq:mul1` estimate. -/
theorem norm_streamFaceCorrectorOneL2_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorOneL2 D μ‖ ≤ Real.sqrt 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro ψ
  simpa only [streamFaceCorrectorOneL2_apply] using
    norm_phaseFaceMap_streamCorrectorOne_le_sqrt_five D hμ ψ

/-- Operator-norm form of the actual second `L²` `eq:mul1` estimate. -/
theorem norm_streamFaceCorrectorTwoL2_le_sqrt_five
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamFaceCorrectorTwoL2 D μ‖ ≤ Real.sqrt 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro ψ
  simpa only [streamFaceCorrectorTwoL2_apply] using
    norm_phaseFaceMap_streamCorrectorTwo_le_sqrt_five D hμ ψ

/-- Operator-norm `L²` `eq:mul2` estimate for the first scalar corrector. -/
theorem norm_streamCorrectorOne_two_le_four_inv_sqrt_mass_opNorm
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D 2 μ‖ ≤ 4 * (Real.sqrt μ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (inv_nonneg.2 (Real.sqrt_nonneg _)))
  intro ψ
  exact norm_streamCorrectorOne_two_le_four_inv_sqrt_mass D hμ ψ

/-- Operator-norm `L²` `eq:mul2` estimate for the second scalar corrector. -/
theorem norm_streamCorrectorTwo_two_le_four_inv_sqrt_mass_opNorm
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D 2 μ‖ ≤ 4 * (Real.sqrt μ)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (inv_nonneg.2 (Real.sqrt_nonneg _)))
  intro ψ
  exact norm_streamCorrectorTwo_two_le_four_inv_sqrt_mass D hμ ψ

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1L2
