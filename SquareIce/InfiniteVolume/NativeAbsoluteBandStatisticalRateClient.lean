import SquareIce.InfiniteVolume.NativeAbsoluteBandStatisticalRate
import SquareIce.InfiniteVolume.NativeAbsoluteBandJointMomentsClient

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FiniteCell.CelisoCorner

noncomputable section

/-- The fourth-order rectangular face estimate has a nonzero equality client:
on `cell22`, the constant-one field has absolute energy four and both sides of
`bandFaceSquareSum_sq_le_face_four` are exactly sixteen. -/
theorem cell22_constantOne_faceFourBudget_sixteen :
    bandFaceSquareSum (fun _ : Rect.Face cell22 => (1 : ℝ)) ^ 2 = 16 ∧
      (cell22.m * cell22.n : ℝ) *
        (∑ _f : Rect.Face cell22, (1 : ℝ) ^ 4) = 16 := by
  constructor <;> norm_num [bandFaceSquareSum, Rect.Face, cell22,
    Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The new deterministic face-to-fourth-moment inequality is therefore
saturated on genuine nonzero rectangular data. -/
theorem cell22_constantOne_faceFourBudget_sharp :
    bandFaceSquareSum (fun _ : Rect.Face cell22 => (1 : ℝ)) ^ 2 =
      (cell22.m * cell22.n : ℝ) *
        (∑ f : Rect.Face cell22, (fun _ : Rect.Face cell22 => (1 : ℝ)) f ^ 4) := by
  norm_num [bandFaceSquareSum, Rect.Face, cell22,
    Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- The literal native charged sample remains a nonzero test observable for
the fourth-order face-moment route.  It is not presented as an E3/E5 or
full-plane instantiation of the cutoff theorem. -/
theorem charged_actualBand_faceSq_pos :
    0 < bandFaceSquareSum (initialOrbitCellData chargedIndex) ^ 2 := by
  rw [initialOrbitCellData_charged_bandFaceSquareSum]
  norm_num

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.Client
