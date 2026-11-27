import SquareIce.Components.ChangingScaleEquatorTwoScale
import SquareIce.Components.RawCumulativeMeanCellDihedralClient

set_option maxHeartbeats 800000

/-!
# Nonzero unequal-scale client of the two-scale equator calculation

The positive-source symmetric model is evaluated at cutoffs `0` and `1`,
square sizes `2` and `4`, an arbitrary fixed phase and common mass `ν=1`.
The one-copy normalized cumulative matrix has nonnegative equator residual;
nonpositive weak equator is equivalent to zero new defect and zero current
mismatch. The mixed upper estimate is stated with its two input bounds
universally quantified, rather than asserting those bounds as proved facts.

The literal fourfold normalized cumulative matrices retain their dihedral
average and scalar four-block form. Their exact equator formula is included.
No nonnegative fourfold defect, nonzero current, strict equator residual,
scale-smallness, `celshort`, `celwide`, `celall`, or physical response is
claimed. The positive source moment witnesses nonzero data, not a numerical
cell-response calculation.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator.Client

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
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator

noncomputable section

/-- Positive-source, unequal-cutoff and unequal-cell client. The first four
conjuncts concern the literal one-copy normalized matrices; the remaining
conjuncts retain the dihedral fourfold expressions and normalization. -/
theorem symmetricModel_zero_one_cutoff_two_four_two_scale_client (σ : Phase) :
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
    0 < ∫ ω, (FiniteOrbitExample.actualBand.value FiniteOrbitExample.seed ω) ^ 2
      ∂symmetricModel.π ∧
    0 ≤ oldScaleEquatorResidual M₀ M ∧
    (oldScaleEquatorResidual M₀ M ≤ 0 ↔
      meanCellDefect M = 0 ∧ oldScaleCurrentResidual M₀ M = 0) ∧
    (∀ {η κ : ℝ}, |meanCellPP00 M - meanCellPP00 M₀| ≤ η →
      |oldScaleCurrentResidual M₀ M| ≤ κ →
      oldScaleEquatorResidual M₀ M ≤
        meanCellDefect M₀ / 2 + meanCellQQ00 M₀ * η + κ) ∧
    oldScaleEquatorResidual R₀ R =
      (meanCellDefect R / 2 + (oldScaleCurrentResidual R₀ R) ^ 2) /
        oldScaleFlux R₀ R ∧
    R₀ = scalarMeanCellFourBlock (meanCellPP00 R₀) (meanCellQQ00 R₀) ∧
    R = scalarMeanCellFourBlock (meanCellPP00 R) (meanCellQQ00 R) ∧
    1 ≤ meanCellInverseFlux R₀ ∧
    1 ≤ meanCellInverseFlux R := by
  dsimp only
  have hqR₀ := cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos
    symmetricModel symmetricOddFiniteField 0 σ (show 0 < 2 by norm_num) 1 (by norm_num)
  have hqR := cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos
    symmetricModel symmetricOddFiniteField 1 σ (show 0 < 4 by norm_num) 1 (by norm_num)
  have hbR : 0 < oldScaleFlux
      (cumulativeNormalizedOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
        0 σ (show 0 < 2 by norm_num) 1 (by norm_num))
      (cumulativeNormalizedOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
        1 σ (show 0 < 4 by norm_num) 1 (by norm_num)) := by
    exact div_pos hqR hqR₀
  have hscalar₀ := cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock
    symmetricModel symmetricOddFiniteField measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    0 σ (show 0 < 2 by norm_num) 1 (by norm_num)
  have hscalar := cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock
    symmetricModel symmetricOddFiniteField measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    1 σ (show 0 < 4 by norm_num) 1 (by norm_num)
  refine ⟨augmented_actualBand_source_second_moment_pos,
    cumulativeNormalized_oldScaleEquatorResidual_nonneg
      symmetricModel symmetricOddFiniteField 0 1 σ (by norm_num) (by norm_num) 1 (by norm_num),
    cumulativeNormalized_oldScaleEquatorResidual_nonpos_iff
      symmetricModel symmetricOddFiniteField 0 1 σ (by norm_num) (by norm_num) 1 (by norm_num),
    ?_,
    oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux _ _ hqR₀.ne' hbR.ne',
    hscalar₀, hscalar,
    nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux
      symmetricModel symmetricOddFiniteField 0 σ (by norm_num) 1 (by norm_num),
    nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux
      symmetricModel symmetricOddFiniteField 1 σ (by norm_num) 1 (by norm_num)⟩
  intro η κ hp hc
  exact cumulativeNormalized_oldScaleEquatorResidual_le_mixed
    symmetricModel symmetricOddFiniteField 0 1 σ (by norm_num) (by norm_num) 1 (by norm_num) hp hc

/-- A separate exact conditional obstruction on the same literal model: if
its new one-copy defect is strictly positive or its current mismatch is
nonzero, nonpositive weak equator is impossible. The premise is retained and
is not asserted as a proved numerical property of the model. -/
theorem symmetricModel_weakEquator_obstruction (σ : Phase)
    (hdeg :
      0 < meanCellDefect
        (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
          1 σ (show 0 < 4 by norm_num) 1 (by norm_num)) ∨
      oldScaleCurrentResidual
        (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
          0 σ (show 0 < 2 by norm_num) 1 (by norm_num))
        (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
          1 σ (show 0 < 4 by norm_num) 1 (by norm_num)) ≠ 0) :
    ¬ oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
        0 σ (show 0 < 2 by norm_num) 1 (by norm_num))
      (cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField
        1 σ (show 0 < 4 by norm_num) 1 (by norm_num)) ≤ 0 := by
  intro he
  have hz := (cumulativeNormalized_oldScaleEquatorResidual_nonpos_iff
    symmetricModel symmetricOddFiniteField 0 1 σ (by norm_num) (by norm_num) 1 (by norm_num)).mp he
  rcases hdeg with hd | hc
  · exact hd.ne' hz.1
  · exact hc hz.2

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator.Client
