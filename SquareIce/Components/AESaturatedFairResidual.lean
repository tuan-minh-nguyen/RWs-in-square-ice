/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefectScalar
import SquareIce.Components.AESaturatedFairPhysical

/-!
# Evaluated direct residual defect at the fair matched datum

The exact fair normalized-cell evaluation supplies the hypothesis of the
conditional two-axis residual estimate.  The source band, square cell,
uniform offsets, joint-cell datum, original residual and product law are
unchanged.  This is a fixed-cell estimate only.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairResidual

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical

set_option maxHeartbeats 800000

noncomputable section

local instance fairResidualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- At the matched native-axis datum `(eᵢ, fairSbar • eᵢ)`, the actual direct
residual second moment is at most `fairSbar * fairDefect / 2` on either axis.
The three symmetries act on the original environment law. -/
theorem integral_augmentedResidualZ_sq_le_fairSbar_mul_fairDefect_div_two
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
          (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i))
        i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
  let p : EuclideanSpace ℝ (Fin 2) :=
    ![AEObservableResponse.e0, AEObservableResponse.e1] i
  have hp : ‖p‖ ^ 2 = 1 := by
    dsimp only [p]
    fin_cases i <;>
      simp [EuclideanSpace.norm_eq, AEObservableResponse.e0,
        AEObservableResponse.e1, Fin.sum_univ_two]
  apply integral_augmentedResidualZ_sq_le_s_mul_d_div_two_of_phaseCentreResponse_eq
    B hs hN ν hν p hp
  change fairCentreResponse B hN ν hν
    (FiniteCell.pair p (AESaturatedFairPhysical.fairSbar B hN ν hν • p))
    (FiniteCell.pair p (AESaturatedFairPhysical.fairSbar B hN ν hν • p)) = _
  rw [← fairLocalEnergy_eq_fairCentreResponse]
  exact fairLocalEnergy_pair_axis_fairSbar
    B hs hreflect htrans hrev hN ν hν i

/-- The unweighted residual square integral is nonnegative for the same actual
source, datum, axis and lattice point. -/
theorem integral_augmentedResidualZ_sq_nonneg
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    0 ≤ ∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN)) :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- Nonnegativity and the evaluated upper bound hold simultaneously for the
literal weighted residual second moment at every native axis. -/
theorem fairResidual_secondMoment_nonneg_and_le
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (i : Axis) (x : Lattice) :
    0 ≤ ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
          (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i))
        i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ∧
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
          (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] i))
        i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
  refine ⟨mul_nonneg hν.le (integral_augmentedResidualZ_sq_nonneg B hN ν hν _ i x), ?_⟩
  exact integral_augmentedResidualZ_sq_le_fairSbar_mul_fairDefect_div_two
    B hs hreflect htrans hrev hN ν hν i x

end
end SquareIce.CelisoDuality.AESaturatedFairResidual
