/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualAreaGluing

set_option maxHeartbeats 800000

/-!
# Direct fair-phase residual defect

The changing-cell residual bound is composed directly with the exact local
`F-R` moment identity. Its right side is the fair-phase integral of the
centre response on the original stationary law, with one datum subtraction.
There is no finite-orbit transport, phase-orbit factor, or auxiliary measure
`η` in this argument.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local instance directDefectOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The normalized augmented local-difference energy is exactly the fair-phase
centre response minus the datum pairing. This is the direct square-cell
identity underlying the residual-defect estimate. -/
theorem nu_mul_integral_augmentedLocalDifference_eq_phaseCentreResponse_sub_datum
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      (∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  let U := squareRect N hN
  let L : Phase → ℝ := fun σ => localDifferenceMoment U
    (phaseJointCellDataMap B σ U 0) (D.π.prod (offsetLaw U)) ν hν P
  let f : Ω × GridOffset U → ℝ := fun a =>
    ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
  calc
    ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) =
        ∫ σ, ν * L σ ∂phaseLaw := by
      change ν * (∫ a, f a ∂(law D).prod (offsetLaw U)) = _
      rw [integral_const_mul]
      congr 1
      exact integral_augmentedLocalDifference_eq_phase_integral B U ν hν P
    _ = ∫ σ, (centreResponse D.π (phaseObservable B σ) hN ν hν P P -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) ∂phaseLaw := by
      apply integral_congr_ae
      exact ae_of_all _ (fun σ => by
        dsimp only [L, U]
        rw [localDifference_moment_eq (μ := D.π.prod (offsetLaw (squareRect N hN)))]
        rw [← phaseCentreResponse_eq_jointCellQuadratic B D.π σ hN ν hν P P])
    _ = (∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const]
      simp

/-- **Direct fair-phase residual-defect bound.** For either axis, the
changing-cell residual second moment on a square cell is bounded by the
centre response on `D.π` minus the exact datum pairing. Seed saturation is
used only for the incident-cell gluing step. -/
theorem augmentedResidualZ_sq_le_phaseCentreResponse
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have harea :
      (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
        ∫ a, ‖localDifference (squareRect N hN) ν hν
          (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
          ∂(law D).prod (offsetLaw (squareRect N hN)) := by
    fin_cases i
    · exact integral_augmentedResidualZ_zero_sq_le_localDifference_energy
        B hs _ ν hν P x
    · exact integral_augmentedResidualZ_one_sq_le_localDifference_energy
        B hs _ ν hν P x
  calc
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν P i a x) ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
        ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
          (augmentedPhaseCellFaceData B (squareRect N hN) a 0) P‖ ^ 2
          ∂(law D).prod (offsetLaw (squareRect N hN))) :=
      mul_le_mul_of_nonneg_left harea hν.le
    _ = _ := nu_mul_integral_augmentedLocalDifference_eq_phaseCentreResponse_sub_datum
      B hN ν hν P

end
end SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
