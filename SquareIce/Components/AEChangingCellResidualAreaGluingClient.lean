/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualAreaGluing

/-!
# Actual dyadic client of two-phase cell-glued residual transport

The client uses the real saturated dyadic band on a two-by-two cell.  Its all-
odd-component finiteness field is retained exactly as supplied to the existing
constructor.  No measure comparison is added: `(1/16) • D.π ≤ D.π` is proved
from `16⁻¹ ≤ 1`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection.GridTranspose SquareIce.CelisoTranspose.DihedralObservable

noncomputable section

local instance clientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The canonical probability law satisfies the measure premise used by the
fourfold transport estimate. -/
theorem invSixteen_smul_stationaryMeasure_le (D : StationaryModel) :
    (16 : ℝ≥0∞)⁻¹ • D.π ≤ D.π := by
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  have h16 : (16 : ℝ≥0∞)⁻¹ ≤ 1 := by norm_num
  exact mul_le_of_le_one_left zero_le h16

/-- Actual dyadic unit-datum client: positive local energy and either axis of
the cell-glued residual bound on a two-by-two cell. -/
theorem dyadicBand_unitDatum_twoByTwo_localEnergy_pos_and_residualZ_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (hν : 0 < (1 : ℝ)) (i : Axis) :
    let B := AEActualBandData.dyadicBand D hfinite n
    let U := squareRect 2 (by norm_num)
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    0 < localGradientMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap B 0 U 0)
        (D.π.prod (offsetLaw U)) 1 hν P ∧
    (∫ a, (augmentedResidualZValue B U 1 hν P i a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≥ 0 ∧
    1 * (∫ a, (augmentedResidualZValue B U 1 hν P i a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      64 * (∫ σ, observableOrbitMean D.π (phaseObservable B σ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw) -
        2 * inner ℝ CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0 := by
  dsimp only
  let B := AEActualBandData.dyadicBand D hfinite n
  let U := squareRect 2 (by norm_num)
  let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hP : P ≠ 0 := by
    intro h
    have he : (CelisoTranspose.SquareOrbit.e0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      congrArg WithLp.fst h
    have hn := CelisoDuality.norm_native_e0
    rw [he, norm_zero] at hn
    norm_num at hn
  have hs : B.IsSeedSaturated :=
    AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite
  refine ⟨?_, integral_nonneg (fun a => sq_nonneg _), ?_⟩
  · exact localEnergy_pos U (phaseJointCellDataMap B 0 U 0)
      (D.π.prod (offsetLaw U)) 1 hν P hP
  · exact augmentedResidualZ_sq_le_phaseOrbitMean B hs
      (invSixteen_smul_stationaryMeasure_le D) (by norm_num) 1 hν P i 0

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.Client
