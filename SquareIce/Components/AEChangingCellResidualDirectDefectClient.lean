/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefect

/-!
# Actual dyadic client of the direct residual-defect bound

The client is the existing seed-saturated two-by-two dyadic actual band, with
nonzero local energy and a unit potential/flux datum. It uses no celiso or
small-mass hypothesis and no fourfold orbit estimate.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.DirectClient

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local instance directClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The actual saturated dyadic band on a two-by-two cell has strictly
positive unit-datum local energy and satisfies the direct centre-response
residual-defect bound on either axis. -/
theorem dyadicBand_unitDatum_twoByTwo_localEnergy_pos_and_directResidualDefect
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
    1 * (∫ a, (augmentedResidualZValue B U 1 hν P i a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      (∫ σ, centreResponse D.π (phaseObservable B σ)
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
  refine ⟨?_, ?_⟩
  · exact localEnergy_pos U (phaseJointCellDataMap B 0 U 0)
      (D.π.prod (offsetLaw U)) 1 hν P hP
  · exact augmentedResidualZ_sq_le_phaseCentreResponse B hs
      (by norm_num) 1 hν P i 0

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing.DirectClient
