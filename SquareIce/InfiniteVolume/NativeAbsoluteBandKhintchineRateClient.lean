/-
Evaluated clients for the grouped cumulative-band fourth-moment route.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponseRateClient

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner

noncomputable section

/-- The exact generic band counts at cutoffs one and two are three and four. -/
theorem bandJ_one_two_eval :
    BandMoments.bandJ 1 ((2 : ℝ) ^ 1) = 3 ∧
      BandMoments.bandJ 1 ((2 : ℝ) ^ 2) = 4 := by
  constructor
  · simpa using bandJ_one_pow 1
  · simpa using bandJ_one_pow 2

/-- The strengthened logarithmic weights evaluate to `1/8` and `1/27`. -/
theorem logThirdCutoffWeight_one_two_eval :
    logThirdCutoffWeight 1 = 1 / 8 ∧ logThirdCutoffWeight 2 = 1 / 27 := by
  have hlog (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  constructor
  · rw [logThirdCutoffWeight, hlog 1]
    norm_num
  · rw [logThirdCutoffWeight, hlog 2]
    norm_num

/-- At upper cutoff two the only full positive native level is level one. -/
theorem bandIndices_one_two_native_eval :
    (BandMoments.bandIndices 1 ((2 : ℝ) ^ 1)).image Nat.succ = {1} := by
  rw [bandIndices_one_pow_image_succ]
  decide

/-- At upper cutoff four the full positive native levels are exactly one and
two. This small ordinary-decide check is not a giant enumeration. -/
theorem bandIndices_one_four_native_eval :
    (BandMoments.bandIndices 1 ((2 : ℝ) ^ 2)).image Nat.succ = {1, 2} := by
  rw [bandIndices_one_pow_image_succ]
  decide

/-- The new interval/cumulative dictionary evaluates on the actual charged
finite-orbit sample at level zero. The interval `(1,1]` contributes zero and
the complete cumulative original field is exactly its level-zero band. -/
theorem finiteOrbit_charged_cumulative_zero_interval_eval :
    normalizedBandBetween 1 ((2 : ℝ) ^ 0)
        (intervalCylinder FiniteOrbitExample.model orbitOddFiniteField 1 ((2 : ℝ) ^ 0)
          (0 : Lattice)) (0 : Lattice) (orbitTestSample chargedIndex).1.1 = 0 ∧
    cumulativeOriginalNormalizedValue FiniteOrbitExample.model orbitOddFiniteField 0
        (0 : Lattice) (orbitTestSample chargedIndex).1.1 =
      AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 0)
        (0 : Lattice) (orbitTestSample chargedIndex).1.1 := by
  have h := normalizedBandBetween_one_pow_eq_cumulative_tail_interval
    FiniteOrbitExample.model orbitOddFiniteField 0 (0 : Lattice)
    (orbitTestSample chargedIndex).1.1
  have h0 : normalizedBandBetween 1 ((2 : ℝ) ^ 0)
      (intervalCylinder FiniteOrbitExample.model orbitOddFiniteField 1 ((2 : ℝ) ^ 0)
        (0 : Lattice)) (0 : Lattice) (orbitTestSample chargedIndex).1.1 = 0 := by
    simpa using h
  refine ⟨h0, ?_⟩
  have hc := cumulativeOriginalNormalizedValue_eq_interval_add_zero
    FiniteOrbitExample.model orbitOddFiniteField 0 (0 : Lattice)
    (orbitTestSample chargedIndex).1.1
  rw [h0, zero_add] at hc
  exact hc

/-- Consolidated evaluated client: a nonempty actual old cell datum, exact
small band counts and the new inverse-third-log weight. -/
theorem native_charged_and_log_third_client :
    bandFaceSquareSum (nativeLevelBandCellData FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 (orbitTestSample chargedIndex)) = 1 ∧
    (BandMoments.bandIndices 1 ((2 : ℝ) ^ 2)).image Nat.succ = {1, 2} ∧
    logThirdCutoffWeight 1 = 1 / 8 := by
  exact ⟨finiteOrbit_charged_levelZero_faceEnergy_eq_one,
    bandIndices_one_four_native_eval, logThirdCutoffWeight_one_two_eval.1⟩

end

end SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate.Client
