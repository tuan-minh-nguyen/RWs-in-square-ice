/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairPhysical
import SquareIce.Components.AEChangingCellResidualAreaGluing

set_option maxHeartbeats 800000

/-!
# Fair normalized-cell corrector estimate

The exact matched-axis fair local energy supplies the cell evaluation in the
existing deterministic `celener` estimate.  The probability space is the
original phase-augmented environment with the original independent square
offset, and the data map is `augmentedPhaseJointCellDataMap` at the origin.
Thus the corrector is the literal zero-boundary Dirichlet potential of the
actual normalized band, not a scalar-index field or a replacement orbit.

The only extra numerical hypothesis is the authentic `fairDefect ≤ 1`
condition used by `celener`.  This is a fixed-cell estimate, with no assertion
that the defect is small or tends to zero.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AESaturatedFairCelener

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open TorusLimit

noncomputable section

local instance fairCelenerNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairCelenerNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance fairCelenerOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Fubini for an arbitrary observable of the actual origin cell on the common
phase/environment/offset law.  No stationarity or seed saturation is needed. -/
theorem integral_augmentedPhaseCellObservable_eq_phase_integral
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (augmentedPhaseCellFaceData B U a 0)
      ∂(law D).prod (offsetLaw U)) =
      ∫ σ, ∫ a, Φ ((phaseJointCellDataMap B σ U 0).toFun a)
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
  let f : Ω × GridOffset U → ℝ := fun a =>
    Φ (augmentedPhaseCellFaceData B U a 0)
  have hi : Integrable f ((law D).prod (offsetLaw U)) :=
    (augmentedPhaseJointCellDataMap B U 0).integrable_comp Φ
  change (∫ a, f a ∂(law D).prod (offsetLaw U)) = _
  rw [integral_prod f hi, integral_prod_symm _ hi.integral_prod_left]
  apply integral_congr_ae
  exact ae_of_all _ (fun σ =>
    (integral_prod _ ((phaseJointCellDataMap B σ U 0).integrable_comp Φ)).symm)

/-- The common-law coarse quadratic is the actual fair centre response. -/
theorem integral_augmentedPhaseCellCoarse_eq_fairCentreResponse
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        ((augmentedPhaseJointCellDataMap B (squareRect N hN) 0).toFun a) ν hν P)
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      fairCentreResponse B hN ν hν P P := by
  calc
    _ = ∫ σ, ∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        ((phaseJointCellDataMap B σ (squareRect N hN) 0).toFun a) ν hν P)
        ∂D.π.prod (offsetLaw (squareRect N hN)) ∂phaseLaw :=
      integral_augmentedPhaseCellObservable_eq_phase_integral B (squareRect N hN)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN) g ν hν P))
    _ = fairCentreResponse B hN ν hν P P := by
      unfold fairCentreResponse
      apply integral_congr_ae
      exact ae_of_all _ (fun σ =>
        (phaseCentreResponse_eq_jointCellQuadratic B D.π σ hN ν hν P P).symm)

lemma nativeAxis_norm_sq (i : Fin 2) :
    ‖![AEObservableResponse.e0, AEObservableResponse.e1] i‖ ^ 2 = 1 := by
  fin_cases i <;>
    simp [EuclideanSpace.norm_eq, AEObservableResponse.e0,
      AEObservableResponse.e1, Fin.sum_univ_two]

/-- **Matched-axis fair `celener` estimate on the actual normalized cell.**
The gradient moment uses the zero-boundary potential, its datum subtraction
and mean-gradient orthogonality are supplied by the existing cell dictionary.
The defect upper bound is retained explicitly; no smallness limit is claimed. -/
theorem abs_fairCellGradientMoment_sub_celiso_le
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 1) (i : Fin 2) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    |ν * cellGradientMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P - (s - ν)| ≤
      s * Real.sqrt d := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar B hN ν hν
  let d := AESaturatedFairPhysical.fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hνs : ν ≤ s := AESaturatedFairPhysical.nu_le_fairSbar B hreflect htrans hN ν hν
  have hd : 0 ≤ d := AESaturatedFairPhysical.fairDefect_nonneg B hs hreflect htrans hN ν hν
  have henergy : fairLocalEnergy B hN ν hν P = 2 * s + s * d / 2 := by
    exact fairLocalEnergy_pair_axis_fairSbar B hs hreflect htrans hrev hN ν hν i
  have hceliso : (∫ a, inner ℝ P (CelisoDuality.cellCoarse U
      ((augmentedPhaseJointCellDataMap B U 0).toFun a) ν hν P)
      ∂(law D).prod (offsetLaw U)) = 2 * s + s * d / 2 := by
    rw [integral_augmentedPhaseCellCoarse_eq_fairCentreResponse]
    rw [← fairLocalEnergy_eq_fairCentreResponse]
    exact henergy
  exact abs_cellGradientMoment_sub_celiso_le U
    (augmentedPhaseJointCellDataMap B U 0) ((law D).prod (offsetLaw U))
    ν hν hνs hd hd1 p hp hceliso

end
end SquareIce.CelisoDuality.AESaturatedFairCelener
