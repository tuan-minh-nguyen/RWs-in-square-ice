import SquareIce.InfiniteVolume.NativeAbsoluteBandJointMoments
import SquareIce.InfiniteVolume.NativeAugmentedDirectResidualObstruction

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ChangingScaleActualStrictFlux
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- The new general `hA` discharge applies to the actual normalized cutoff-zero
band at its charged native sample. The zero old field is only the same
constant test field used by the existing response client. -/
theorem charged_actualBand_jointMoment_integrable :
    Integrable (fun a => oldMinimizerEnergySq cell22 1 one_pos
      (augmentedCellFaceData (constantAugmentedField 0) cell22 a 0) cornerDatum *
      bandFaceSquareSum (augmentedCellFaceData
        (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
        cell22 a 0)) (Measure.dirac (orbitTestSample chargedIndex)) := by
  exact integrable_oldMinimizerEnergySq_mul_augmentedCellFaceData
    (μ := Measure.dirac (orbitTestSample chargedIndex)) cell22
    (constantAugmentedField 0)
    (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
    1 one_pos cornerDatum

/-- Exact nonzero actual-data evaluation: the literal joint statistic is one.
The charged band is the native normalized cutoff, not a surrogate cell. -/
theorem charged_actualBand_jointMoment_eq_one :
    absoluteBandSecondMoment cell22
      (augmentedCellFaceData (constantAugmentedField 0) cell22 · 0)
      (augmentedCellFaceData
        (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
        cell22 · 0)
      (Measure.dirac (orbitTestSample chargedIndex)) 1 one_pos cornerDatum = 1 := by
  simp only [absoluteBandSecondMoment, integral_dirac]
  rw [augmentedCellFaceData_constant]
  change oldMinimizerEnergySq cell22 1 one_pos (zeroOrbitCellData chargedIndex)
      cornerDatum * bandFaceSquareSum (initialOrbitCellData chargedIndex) = 1
  rw [zeroOrbitCellData_oldMinimizerEnergySq,
    initialOrbitCellData_charged_bandFaceSquareSum]
  norm_num

/-- The same nonzero statistic is covered by the explicit general cap. -/
theorem charged_actualBand_jointMoment_le_cap :
    absoluteBandSecondMoment cell22
      (augmentedCellFaceData (constantAugmentedField 0) cell22 · 0)
      (augmentedCellFaceData
        (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
        cell22 · 0)
      (Measure.dirac (orbitTestSample chargedIndex)) 1 one_pos cornerDatum ≤
    absoluteBandBoundedCap cell22 1 (constantAugmentedField 0).bound
      (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0).bound
      cornerDatum := by
  exact absoluteBandSecondMoment_le_absoluteBandBoundedCap
    (μ := Measure.dirac (orbitTestSample chargedIndex)) cell22
    (constantAugmentedField 0)
    (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
    1 one_pos cornerDatum

/-- Native successor client on the original augmented law and independent
offset law. No Dirac or product-measure replacement occurs in this test. -/
theorem finiteOrbit_native_successor_hA_hC :
    (Integrable (fun a => oldMinimizerEnergySq cell22 1 one_pos
      (nativeOldCellData FiniteOrbitExample.model orbitOddFiniteField 0 cell22 a)
        cornerDatum * bandFaceSquareSum
      (nativeNextBandCellData FiniteOrbitExample.model orbitOddFiniteField 0 cell22 a))
      ((law FiniteOrbitExample.model).prod (offsetLaw cell22))) ∧
    (Integrable (fun a => oldMinimizerDatumFaceBound cell22 1
      (nativeOldCellData FiniteOrbitExample.model orbitOddFiniteField 0 cell22 a)
        cornerDatum * bandFaceSquareSum
      (nativeNextBandCellData FiniteOrbitExample.model orbitOddFiniteField 0 cell22 a))
      ((law FiniteOrbitExample.model).prod (offsetLaw cell22))) := by
  exact ⟨integrable_native_absoluteBandMoment FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 1 one_pos cornerDatum,
    integrable_native_datumFaceMoment FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 1 cornerDatum⟩

/-- Consolidated nonzero client: actual native band data, exact value one and
an explicit finite upper envelope. -/
theorem charged_actualBand_jointMoment_client :
    absoluteBandSecondMoment cell22
      (augmentedCellFaceData (constantAugmentedField 0) cell22 · 0)
      (augmentedCellFaceData
        (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
        cell22 · 0)
      (Measure.dirac (orbitTestSample chargedIndex)) 1 one_pos cornerDatum = 1 ∧
    absoluteBandSecondMoment cell22
      (augmentedCellFaceData (constantAugmentedField 0) cell22 · 0)
      (augmentedCellFaceData
        (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0)
        cell22 · 0)
      (Measure.dirac (orbitTestSample chargedIndex)) 1 one_pos cornerDatum ≤
    absoluteBandBoundedCap cell22 1 (constantAugmentedField 0).bound
      (cumulativeAugmentedFaceField FiniteOrbitExample.model orbitOddFiniteField 0).bound
      cornerDatum := by
  exact ⟨charged_actualBand_jointMoment_eq_one, charged_actualBand_jointMoment_le_cap⟩

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.Client
