/-
Clients for the native cross-scale and weighted response estimates.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponseRate
import SquareIce.InfiniteVolume.NativeAbsoluteBandJointMomentsClient

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate.Client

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
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- The arbitrary-level wrapper is the existing literal native cutoff-zero band
on the charged sample. Its absolute face energy is exactly one. -/
theorem finiteOrbit_charged_levelZero_faceEnergy_eq_one :
    bandFaceSquareSum (nativeLevelBandCellData FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 (orbitTestSample chargedIndex)) = 1 := by
  calc
    bandFaceSquareSum (nativeLevelBandCellData FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 (orbitTestSample chargedIndex)) =
      bandFaceSquareSum (nativeOldCellData FiniteOrbitExample.model
        orbitOddFiniteField 0 cell22 (orbitTestSample chargedIndex)) := by
        congr 1
        funext f
        symm
        simpa using (nativeOldCellData_apply_eq_sum_levelBands
          FiniteOrbitExample.model orbitOddFiniteField 0 cell22
          (orbitTestSample chargedIndex) f)
    _ = bandFaceSquareSum (initialOrbitCellData chargedIndex) := rfl
    _ = 1 := initialOrbitCellData_charged_bandFaceSquareSum

/-- At cutoff one the old datum is exactly the sum of its two native one-copy
levels, including the original phase, offset and multiplicity data. -/
theorem finiteOrbit_charged_oldCutoffOne_expansion (f : Rect.Face cell22) :
    nativeOldCellData FiniteOrbitExample.model orbitOddFiniteField 1 cell22
      (orbitTestSample chargedIndex) f =
    nativeLevelBandCellData FiniteOrbitExample.model orbitOddFiniteField 0 cell22
      (orbitTestSample chargedIndex) f +
    nativeLevelBandCellData FiniteOrbitExample.model orbitOddFiniteField 1 cell22
      (orbitTestSample chargedIndex) f := by
  rw [nativeOldCellData_apply_eq_sum_levelBands]
  norm_num [Finset.sum_range_succ]

/-- Fully aligned levels saturate the finite face-energy Cauchy calculation:
both sides are `4*(N+1)^2` on `cell22`. This isolates the quadratic mechanism;
it is a numerical sharpness test, not an intended full-plane law. -/
theorem cell22_aligned_levels_faceBudget_sharp (N : ℕ) :
    bandFaceSquareSum (fun _f : Rect.Face cell22 =>
      ∑ _n ∈ Finset.range (N + 1), (1 : ℝ)) =
    (N + 1 : ℝ) * ∑ _n ∈ Finset.range (N + 1),
      bandFaceSquareSum (fun _f : Rect.Face cell22 => (1 : ℝ)) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  norm_num [bandFaceSquareSum, Rect.Face, cell22,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- The logarithmic weights are the actual inverse fourth powers: at levels
one and two they are `1/16` and `1/81`, respectively. -/
theorem logFourthCutoffWeight_one_two_eval :
    logFourthCutoffWeight 1 = 1 / 16 ∧ logFourthCutoffWeight 2 = 1 / 81 := by
  have hlog (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ N) = (N : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  constructor
  · rw [logFourthCutoffWeight, hlog 1]
    norm_num
  · rw [logFourthCutoffWeight, hlog 2]
    norm_num

/-- Nonempty consolidated client: the native base band is nonzero and the
quadratic aligned test is an equality at `N=3`, with both sides `64`. -/
theorem cell22_aligned_levelThree_eval :
    bandFaceSquareSum (nativeLevelBandCellData FiniteOrbitExample.model
      orbitOddFiniteField 0 cell22 (orbitTestSample chargedIndex)) = 1 ∧
    bandFaceSquareSum (fun _f : Rect.Face cell22 =>
      ∑ _n ∈ Finset.range (3 + 1), (1 : ℝ)) = 64 ∧
    (3 + 1 : ℝ) * ∑ _n ∈ Finset.range (3 + 1),
      bandFaceSquareSum (fun _f : Rect.Face cell22 => (1 : ℝ)) = 64 := by
  refine ⟨finiteOrbit_charged_levelZero_faceEnergy_eq_one, ?_, ?_⟩
  · norm_num [bandFaceSquareSum, Rect.Face, cell22,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
  · norm_num [bandFaceSquareSum, Rect.Face, cell22,
      Fintype.sum_prod_type, Fin.sum_univ_succ]

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate.ResponseRate.Client
