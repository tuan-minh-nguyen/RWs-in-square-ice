/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativeMeanCellDihedral
import SquareIce.Components.AEChangingCellResidualDihedralClient

/-!
# Nonzero positive-cutoff client of the cumulative dihedral blocks

The law is the explicit dihedral-and-reversal average of the genuine
sixteen-sample orbit.  The cutoff is one (so the sums include levels zero and
one), the response cell is the literal two-by-two square and the mass is one.
The positive source moment and the two scalar four-block matrices are proved
on this same carrier.  This is not a changing-scale or small-defect theorem.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.Client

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

noncomputable section

/-- Positive-cutoff, nonzero-client certificate.  In particular the matrix
statements are not tested on a zero field or on cutoff zero alone. -/
theorem symmetricModel_cutoff_one_twoByTwo_cumulative_block_client (σ : Phase) :
    let hNcell : 0 < 2 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    let R := cumulativeRawOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
      1 σ hNcell 1 hν
    let K := cumulativeNormalizedOrbitMeanCellMatrix symmetricModel symmetricOddFiniteField
      1 σ hNcell 1 hν
    0 < ∫ ω, (FiniteOrbitExample.actualBand.value FiniteOrbitExample.seed ω) ^ 2
      ∂symmetricModel.π ∧
    R = scalarMeanCellFourBlock (R (Sum.inl 0) (Sum.inl 0))
      (R (Sum.inr 0) (Sum.inr 0)) ∧
    K = scalarMeanCellFourBlock (K (Sum.inl 0) (Sum.inl 0))
      (K (Sum.inr 0) (Sum.inr 0)) ∧
    0 < meanCellQQ00 R ∧ 0 < meanCellQQ00 K ∧
    1 ≤ meanCellInverseFlux R ∧ 1 ≤ meanCellInverseFlux K ∧
    cumulativeRawMeanCellMatrix symmetricModel symmetricOddFiniteField 1 σ hNcell 1 hν
      (Sum.inl 0) (Sum.inr 1) = 0 ∧
    cumulativeNormalizedMeanCellMatrix symmetricModel symmetricOddFiniteField 1 σ hNcell 1 hν
      (Sum.inl 0) (Sum.inr 1) = 0 ∧
    meanCellPressure R - meanCellPressure K =
      (meanCellDefect R - meanCellDefect K) / 2 := by
  dsimp only
  exact ⟨augmented_actualBand_source_second_moment_pos,
    cumulativeRawOrbitMeanCellMatrix_eq_scalarFourBlock symmetricModel
      symmetricOddFiniteField measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
      1 σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedOrbitMeanCellMatrix_eq_scalarFourBlock symmetricModel
      symmetricOddFiniteField measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
      1 σ (by norm_num) 1 (by norm_num),
    cumulativeRawOrbitMeanCellMatrix_qq00_pos symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    cumulativeNormalizedOrbitMeanCellMatrix_qq00_pos symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    nu_le_cumulativeRawOrbitMeanCell_inverseFlux symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    nu_le_cumulativeNormalizedOrbitMeanCell_inverseFlux symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num),
    cumulativeRawMeanCellMatrix_pq_reverse_eq_zero symmetricModel symmetricOddFiniteField
      measurePreserving_reverse_symmetricModel 1 σ (by norm_num) 1 (by norm_num) 0 1,
    cumulativeNormalizedMeanCellMatrix_pq_reverse_eq_zero symmetricModel symmetricOddFiniteField
      measurePreserving_reverse_symmetricModel 1 σ (by norm_num) 1 (by norm_num) 0 1,
    cumulativeOrbitMeanCellPressure_correction symmetricModel symmetricOddFiniteField
      1 σ (by norm_num) 1 (by norm_num)⟩

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.Client
