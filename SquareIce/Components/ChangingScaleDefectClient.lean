import SquareIce.Components.ChangingScaleDefect
import SquareIce.Components.RawCumulativeMeanCellDihedralClient

set_option maxHeartbeats 800000

/-!
# Nonconstant unequal-cutoff client of the defect correction

On the explicit dihedral-and-reversal model with positive band source, the
reference cutoff and square are `0` and `2`, and the new cutoff and square are
`1` and `4`. The phase is arbitrary but fixed throughout. Unit mass is used
without identifying the local inverse flux with a global coefficient.

The one-copy cumulative matrices prove the current/equator inequality with no
extra hypothesis. Their fourfold counterparts show that the exact correction
continues to use the same scalar `pp/qq` blocks at these unequal cutoffs and
cells. No numerical value, no sign of the change of defect, and no
`celshort/celwide` contraction is claimed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.Client

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open RawCumulativeMeanCellDihedral
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect

noncomputable section

/-- Positive-source client with strictly changing cutoff and cell size. The
first matrix pair is the literal one-copy cumulative response, while `R₀`
and `R` are its fourfold scalar-block versions at the same two data sets. -/
theorem symmetricModel_zero_one_cutoff_two_four_cell_client (σ : Phase) :
    let hN₀ : 0 < 2 := by norm_num
    let hN : 0 < 4 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    let M₀ := cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
      0 σ hN₀ 1 hν
    let M := cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
      1 σ hN 1 hν
    let R₀ := cumulativeNormalizedOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
      0 σ hN₀ 1 hν
    let R := cumulativeNormalizedOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
      1 σ hN 1 hν
    0 < (1 : ℕ) ∧ 2 < 4 ∧
    0 < ∫ ω, (FiniteOrbitExample.actualBand.value FiniteOrbitExample.seed ω) ^ 2
      ∂symmetricModel.π ∧
    0 < meanCellQQ00 M₀ ∧ 0 < meanCellQQ00 M ∧
    0 ≤ meanCellDefect M₀ ∧ 0 ≤ meanCellDefect M ∧
    1 ≤ meanCellInverseFlux M₀ ∧ 1 ≤ meanCellInverseFlux M ∧
    (oldScaleCurrentResidual M₀ M) ^ 2 ≤
      oldScaleFlux M₀ M * oldScaleEquatorResidual M₀ M ∧
    R₀ = scalarMeanCellFourBlock (meanCellPP00 R₀) (meanCellQQ00 R₀) ∧
    R = scalarMeanCellFourBlock (meanCellPP00 R) (meanCellQQ00 R) ∧
    0 < meanCellQQ00 R₀ ∧ 0 < meanCellQQ00 R ∧
    1 ≤ meanCellInverseFlux R₀ ∧ 1 ≤ meanCellInverseFlux R ∧
    meanCellDefect R =
      2 * oldScaleFlux R₀ R * oldScaleEquatorResidual R₀ R -
        2 * (oldScaleCurrentResidual R₀ R) ^ 2 := by
  dsimp only
  have hinvM₀ : (1 : ℝ) ≤ meanCellInverseFlux
      (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
        0 σ (show 0 < 2 by norm_num) 1 (by norm_num)) := by
    simpa only [meanCellInverseFlux, meanCellQQ00, cumulativeNormalizedMeanCellMatrix,
      cumulativeNormalizedPhaseObservable, nativeMeanCellBasis, Matrix.cons_val_zero] using
      (nu_le_centreResponse_fixedPhase_qq00_inv
        (cumulativeAugmentedFaceField symmetricModel symmetricOddFiniteField 0)
        σ (μ := symmetricModel.π) (show 0 < 2 by norm_num) 1 (by norm_num))
  have hinvM : (1 : ℝ) ≤ meanCellInverseFlux
      (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
        1 σ (show 0 < 4 by norm_num) 1 (by norm_num)) := by
    simpa only [meanCellInverseFlux, meanCellQQ00, cumulativeNormalizedMeanCellMatrix,
      cumulativeNormalizedPhaseObservable, nativeMeanCellBasis, Matrix.cons_val_zero] using
      (nu_le_centreResponse_fixedPhase_qq00_inv
        (cumulativeAugmentedFaceField symmetricModel symmetricOddFiniteField 1)
        σ (μ := symmetricModel.π) (show 0 < 4 by norm_num) 1 (by norm_num))
  have hscalar₀ := cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock
    symmetricModel symmetricOddFiniteField measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    0 σ (show 0 < 2 by norm_num) 1 (by norm_num)
  have hscalar := cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock
    symmetricModel symmetricOddFiniteField measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    1 σ (show 0 < 4 by norm_num) 1 (by norm_num)
  have hqqR₀ := cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos
    symmetricModel symmetricOddFiniteField 0 σ (show 0 < 2 by norm_num) 1 (by norm_num)
  refine ⟨by norm_num, by norm_num, augmented_actualBand_source_second_moment_pos,
    cumulativeNormalizedMeanCellMatrix_qq00_pos symmetricModel symmetricOddFiniteField
      0 σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellMatrix_qq00_pos symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellDefect_nonneg symmetricModel symmetricOddFiniteField
      0 σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellDefect_nonneg symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    hinvM₀, hinvM,
    cumulativeNormalized_currentResidual_sq_le_equator symmetricModel symmetricOddFiniteField
      0 1 σ (by norm_num) (by norm_num) 1 (by norm_num),
    hscalar₀, hscalar, hqqR₀,
    cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux symmetricModel symmetricOddFiniteField
      0 σ (by norm_num) 1 (by norm_num),
    nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    meanCellDefect_eq_equator_sub_current_sq _ _ hqqR₀.ne'⟩

/-- A concrete positive member of the equal-pressure family at `δ=2`,
`t=1/4`, with candidate contraction factor `θ=1/2`. -/
theorem equalPressureScalarBlock_two_quarter_client :
    meanCellDefect (referenceScalarBlock 2) = 2 ∧
    meanCellDefect (equalPressureScalarBlock 2 (1 / 4 : ℝ)) = 2 ∧
    oldScaleCurrentResidual (referenceScalarBlock 2)
      (equalPressureScalarBlock 2 (1 / 4 : ℝ)) = -(1 / 4 : ℝ) ∧
    (1 / 2 : ℝ) * meanCellDefect (referenceScalarBlock 2) <
      meanCellDefect (equalPressureScalarBlock 2 (1 / 4 : ℝ)) := by
  have hδ : (0 : ℝ) < 2 := by norm_num
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  have ht1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hθ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨_, _, _, _, _, _, _, _, hcurrent, _, hcontraction⟩ :=
    equalPressureScalarBlock_obstructs_positivity_only_contraction hδ ht ht1 hθ
  exact ⟨meanCellDefect_referenceScalarBlock 2,
    meanCellDefect_equalPressureScalarBlock (by norm_num), hcurrent, hcontraction⟩

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.Client
