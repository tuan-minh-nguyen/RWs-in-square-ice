/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativeMeanCellCorrection

/-!
# Nonzero finite-orbit client of the cumulative response correction

At the established positive four-mark level, conditional cumulative raw and
normalized second moments are strictly different.  On that same positive
cutoff and the square two-by-two cell, both actual mean-cell flux responses
are nonzero, both local defects are nonnegative, and their exact pressure
correction is the defect difference divided by two.  No identification between
the scalar conditional factor and either response matrix is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection.Client

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments RawComponentConditionalMoments
open RawCumulativePhysicalComparison RawCumulativePhysicalComparison.Client
open RawComponentConditionalMoments.Client
open CompatibleO1 SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.FiniteOrbitExample SquareIce.Environment.Torus
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open RawCumulativeMeanCellCorrection

noncomputable section

/-- The existing positive four-mark evidence alongside the new actual-cell
response client at the same cutoff. -/
theorem finiteOrbit_positiveLevel_nonzero_correction_client :
    let k := defectPositiveLevel
    let hNcell : 0 < 2 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    2 ≤ k ∧ defectMarks.card = 4 ∧
      (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalCumulativeNormalizedBand k defectMarks goodSeeds_defectMarks seed ε) ^ 2) <
      (𝔼 ε : physicalComponents defectMarks goodSeeds_defectMarks → Bool,
        (conditionalCumulativeRawBand k defectMarks goodSeeds_defectMarks seed ε) ^ 2) ∧
    0 < meanCellQQ00 (cumulativeRawMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) ∧
    0 < meanCellQQ00 (cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) ∧
    0 ≤ meanCellDefect (cumulativeRawMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) ∧
    0 ≤ meanCellDefect (cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) ∧
    meanCellPressure (cumulativeRawMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) -
    meanCellPressure (cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) =
    (meanCellDefect (cumulativeRawMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν) -
    meanCellDefect (cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField k 0 hNcell 1 hν)) / 2 := by
  dsimp only
  exact ⟨two_le_defectPositiveLevel, defectMarks_card,
    expect_defect_conditionalCumulativeNormalizedBand_sq_lt_raw,
    cumulativeRawMeanCellMatrix_qq00_pos FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel 0 (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellMatrix_qq00_pos FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel 0 (by norm_num) 1 (by norm_num),
    cumulativeRawMeanCellDefect_nonneg FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel 0 (by norm_num) 1 (by norm_num),
    cumulativeNormalizedMeanCellDefect_nonneg FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel 0 (by norm_num) 1 (by norm_num),
    cumulativeMeanCellPressure_correction FiniteOrbitExample.model orbitOddFiniteField
      defectPositiveLevel 0 (by norm_num) 1 (by norm_num)⟩

end

end SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection.Client
