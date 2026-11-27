/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAbsoluteBandConversion
import SquareIce.InfiniteVolume.NativeAbsoluteBandResponseClient

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Nonzero-old-field client of the absolute-band conversion

The old observable is the actual bounded covariant constant field of height
`1/2`.  The new observable is the charged literal normalized native band used
by the existing finite-orbit client, on the same finite environment/phase/
offset index.  Both absolute face square sums are one.  At unit rate and the
unit horizontal potential datum, the full old-minimizer weight is exactly two
and the absolute-band second moment at the charged atom is exactly two.  The
explicit datum/old-face conversion gives the evaluated upper bound nine.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.Client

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
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ChangingScaleActualStrictFlux
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- Actual bounded covariant old field on the same native finite test index. -/
def halfOrbitCellData (z : OrbitTestIndex) : Rect.Face cell22 → ℝ :=
  fieldCellFaceData (constantFaceField (1 / 2)) cell22
    ((orbitTestSample z).1.1, z.2) 0

@[simp] lemma halfOrbitCellData_eq_half (z : OrbitTestIndex) :
    halfOrbitCellData z = (fun _ => 1 / 2) := by
  exact constantFaceField_cellData cell22 ((orbitTestSample z).1.1, z.2) 0 (1 / 2)

/-- The nonzero old field has one unit of absolute face energy on `cell22`. -/
theorem halfOrbitCellData_bandFaceSquareSum :
    bandFaceSquareSum (halfOrbitCellData chargedIndex) = 1 := by
  rw [halfOrbitCellData_eq_half]
  norm_num [bandFaceSquareSum, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Exact full old-minimizer weight, including its nonzero unscaled residual. -/
theorem halfOrbitCellData_oldMinimizerEnergySq :
    oldMinimizerEnergySq cell22 1 one_pos (halfOrbitCellData chargedIndex)
      cornerDatum = 2 := by
  rw [halfOrbitCellData_eq_half, cornerDatum]
  have h := oldMinimizerEnergySq_constantStream_potentialDatum_unit
    cell22 (1 / 2) ![1, 0]
  norm_num at h ⊢
  exact h

/-- The explicit old-datum/old-face cap evaluates to nine. -/
theorem halfOrbitCellData_datumFaceBound :
    oldMinimizerDatumFaceBound cell22 1 (halfOrbitCellData chargedIndex)
      cornerDatum = 9 := by
  unfold oldMinimizerDatumFaceBound
  rw [halfOrbitCellData_bandFaceSquareSum]
  norm_num [cornerDatum, potentialDatum,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Dirac evaluation of the literal absolute statistic for nonzero old data
and the actual charged native band. -/
theorem halfOrbit_absoluteBandSecondMoment_dirac :
    absoluteBandSecondMoment cell22 halfOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum = 2 := by
  simp only [absoluteBandSecondMoment, integral_dirac]
  rw [halfOrbitCellData_oldMinimizerEnergySq,
    initialOrbitCellData_charged_bandFaceSquareSum]
  norm_num

/-- The general integrated conversion specializes to the numerical inequality
`2 ≤ 9` without replacing either actual cell-data map. -/
theorem halfOrbit_absoluteBandSecondMoment_le_nine :
    absoluteBandSecondMoment cell22 halfOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 9 := by
  have h := absoluteBandSecondMoment_le_datumFaceMoment
    cell22 halfOrbitCellData initialOrbitCellData (Measure.dirac chargedIndex)
    1 one_pos cornerDatum Integrable.of_finite Integrable.of_finite
  simp only [integral_dirac] at h
  rw [halfOrbitCellData_datumFaceBound,
    initialOrbitCellData_charged_bandFaceSquareSum] at h
  norm_num at h ⊢
  exact h

/-- Nonempty client package: genuinely nonzero old data, a nonzero native
band, exact statistic two, and evaluated explicit cap nine. -/
theorem charged_nonzeroOld_nativeBand_conversion_client :
    halfOrbitCellData chargedIndex ≠ (fun _ => 0) ∧
    bandFaceSquareSum (initialOrbitCellData chargedIndex) = 1 ∧
    oldMinimizerEnergySq cell22 1 one_pos (halfOrbitCellData chargedIndex)
      cornerDatum = 2 ∧
    absoluteBandSecondMoment cell22 halfOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum = 2 ∧
    absoluteBandSecondMoment cell22 halfOrbitCellData initialOrbitCellData
      (Measure.dirac chargedIndex) 1 one_pos cornerDatum ≤ 9 := by
  refine ⟨?_, initialOrbitCellData_charged_bandFaceSquareSum,
    halfOrbitCellData_oldMinimizerEnergySq,
    halfOrbit_absoluteBandSecondMoment_dirac,
    halfOrbit_absoluteBandSecondMoment_le_nine⟩
  intro hzero
  have h := congrFun hzero (0, 0)
  norm_num [halfOrbitCellData_eq_half] at h

end

end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.Client
