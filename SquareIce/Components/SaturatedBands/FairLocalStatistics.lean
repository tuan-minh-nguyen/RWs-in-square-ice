/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairCelener

set_option maxHeartbeats 800000

/-!
# Potential and massive-primal statistics on normalized phase-joint cells

This file adds the zero-boundary potential moment missing from the direct
changing-cell residual dictionary. The finite-range map and its probability
measure are arguments, so the legacy environment/offset law and the literal
phase-augmented law are never identified. The constants in the Poincare and
common-scale bounds retain the actual rectangle radius and matched fair flux.
No full-plane response, omitted-stream estimate, or small-defect limit is
asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Normalized second moment of the literal zero-boundary minimizing
potential on a finite cell-data map. -/
def cellPotentialMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, Rect.vertexInner U (localPotential U ν hν (A.toFun a) P).1
    (localPotential U ν hν (A.toFun a) P).1 ∂μ

/-- The unprojected massive corrector energy. The factor `2 * lambda` is the
actual residual mass used by `celmass2`; the gradient moment already contains
both coordinate directions. -/
def cellMassivePrimalMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) : ℝ :=
  2 * lambda * cellPotentialMoment U A μ ν hν P +
    ν * cellGradientMoment U A μ ν hν P

/-- The normalized weighted vertex square is nonnegative. -/
theorem cellPotentialMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ cellPotentialMoment U A μ ν hν P := by
  unfold cellPotentialMoment
  apply integral_nonneg
  intro a
  unfold Rect.vertexInner
  apply mul_nonneg (inv_nonneg.mpr (Rect.area_pos U).le)
  apply Finset.sum_nonneg
  intro x _
  have hw : 0 ≤ Rect.vertexWeight U x := (Rect.vertexWeight_pos U x).le
  nlinarith [sq_nonneg ((localPotential U ν hν (A.toFun a) P).1 x)]

/-- Ordinary zero-boundary Poincare inequality after integration over any
finite cell-data map. The rectangle-width factor is exactly `U.m²`. -/
theorem cellPotentialMoment_le_radius_sq_mul_cellGradient
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellPotentialMoment U A μ ν hν P ≤
      (U.m : ℝ) ^ 2 * cellGradientMoment U A μ ν hν P := by
  have hV : Integrable (fun a => Rect.vertexInner U
      (localPotential U ν hν (A.toFun a) P).1
      (localPotential U ν hν (A.toFun a) P).1) μ :=
    A.integrable_comp (fun g => Rect.vertexInner U
      (localPotential U ν hν g P).1 (localPotential U ν hν g P).1)
  have hG : Integrable (fun a => ‖Rect.dirichletGradient U
      (localPotential U ν hν (A.toFun a) P)‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖Rect.dirichletGradient U
      (localPotential U ν hν g P)‖ ^ 2)
  unfold cellPotentialMoment cellGradientMoment
  rw [← integral_const_mul]
  apply integral_mono hV (hG.const_mul _)
  intro a
  exact FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
    (localPotential U ν hν (A.toFun a) P)

/-- Poincare controls the complete massive corrector energy by its
zero-boundary gradient, with no additional statistical premise. -/
theorem cellMassivePrimalMoment_le_two_add_nu_mul_cellGradient
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    cellMassivePrimalMoment U A μ ν hν P lambda ≤
      (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
        cellGradientMoment U A μ ν hν P := by
  have hp := cellPotentialMoment_le_radius_sq_mul_cellGradient
    U A μ ν hν P
  unfold cellMassivePrimalMoment
  calc
    2 * lambda * cellPotentialMoment U A μ ν hν P +
        ν * cellGradientMoment U A μ ν hν P ≤
      2 * lambda * ((U.m : ℝ) ^ 2 * cellGradientMoment U A μ ν hν P) +
        ν * cellGradientMoment U A μ ν hν P := by gcongr
    _ = _ := by ring

/-- On the legacy law the new potential moment is definitionally the normalized
cell form whose stationary conversion was already proved. -/
theorem cellPotentialMoment_eq_tiledPotential_sq
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellPotentialMoment U (fieldCellDataMap G U 0) (jointLaw D U) ν hν P =
      ∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 2 ∂jointLaw D U := by
  unfold cellPotentialMoment
  simp only [fieldCellDataMap_toFun]
  exact integral_tiledPotential_vertexInner D G U ν hν P

/-- The generic massive cell moment is exactly the unprojected legacy tiled
trial energy, with no change of mass or face-energy convention. -/
theorem cellMassivePrimalMoment_eq_twoJointMassiveEnergy
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) :
    cellMassivePrimalMoment U (fieldCellDataMap G U 0) (jointLaw D U)
        ν hν P lambda =
      twoJointMassiveEnergy D U ν lambda (augmentedTiledTrial D G U ν hν P) := by
  rw [twoJointMassiveEnergy_augmentedTiledTrial_eq_offset]
  unfold cellMassivePrimalMoment cellGradientMoment
  rw [cellPotentialMoment_eq_tiledPotential_sq]
  rfl

/-- Exact source-facing identification with `celmass2Primal`. -/
theorem cellMassivePrimalMoment_eq_celmass2Primal
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) :
    cellMassivePrimalMoment U (fieldCellDataMap G U 0) (jointLaw D U)
        ν hν P lambda = celmass2Primal D G U ν hν P lambda := by
  rw [cellMassivePrimalMoment_eq_twoJointMassiveEnergy]
  rw [celmass2Primal, twoJointMassiveEnergy_eq_actual_joint_hEnergy D U hν]

/-- A genuine cell-energy identity bounds the potential with the same `2 / ν`
constant as the corrector gradient and the explicit squared radius. -/
theorem cellPotentialMoment_le_commonScale_of_celiso
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) {r : ℝ}
    (hmr : (U.m : ℝ) = r)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν (FiniteCell.pair p (s • p)))
      ∂μ = 2 * s + s * d / 2) :
    cellPotentialMoment U A μ ν hν (FiniteCell.pair p (s • p)) ≤
      (2 * ν⁻¹) * r ^ 2 * s := by
  have hpot := cellPotentialMoment_le_radius_sq_mul_cellGradient
    U A μ ν hν (FiniteCell.pair p (s • p))
  have hgrad := cellGradientMoment_le_two_inv_nu_mul_of_celiso
    U A μ ν hν hνs hd hd1 p hp hceliso
  rw [hmr] at hpot
  calc
    _ ≤ r ^ 2 * cellGradientMoment U A μ ν hν
        (FiniteCell.pair p (s • p)) := hpot
    _ ≤ r ^ 2 * ((2 * ν⁻¹) * s) :=
      mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = _ := by ring

/-- The exact massive-primal comparison has the Poincare mass error on the
right; it is not replaced by a response estimate. -/
theorem abs_cellMassivePrimalMoment_sub_celiso_le
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν (FiniteCell.pair p (s • p)))
      ∂μ = 2 * s + s * d / 2) :
    |cellMassivePrimalMoment U A μ ν hν (FiniteCell.pair p (s • p)) lambda -
      (s - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 *
        cellGradientMoment U A μ ν hν (FiniteCell.pair p (s • p)) +
        s * Real.sqrt d := by
  let P0 := cellPotentialMoment U A μ ν hν (FiniteCell.pair p (s • p))
  let G0 := cellGradientMoment U A μ ν hν (FiniteCell.pair p (s • p))
  have hgrad := abs_cellGradientMoment_sub_celiso_le
    U A μ ν hν hνs hd hd1 p hp hceliso
  have hpoincare := cellPotentialMoment_le_radius_sq_mul_cellGradient
    U A μ ν hν (FiniteCell.pair p (s • p))
  have hmass : 0 ≤ 2 * lambda * P0 := by
    dsimp [P0]
    exact mul_nonneg (by positivity) (cellPotentialMoment_nonneg U A μ ν hν _)
  change |2 * lambda * P0 + ν * G0 - (s - ν)| ≤
    2 * lambda * (U.m : ℝ) ^ 2 * G0 + s * Real.sqrt d
  calc
    |2 * lambda * P0 + ν * G0 - (s - ν)| =
        |2 * lambda * P0 + (ν * G0 - (s - ν))| := by congr 1; ring
    _ ≤ |2 * lambda * P0| + |ν * G0 - (s - ν)| := abs_add_le _ _
    _ = 2 * lambda * P0 + |ν * G0 - (s - ν)| := by rw [abs_of_nonneg hmass]
    _ ≤ 2 * lambda * ((U.m : ℝ) ^ 2 * G0) + s * Real.sqrt d := by
      have hmul := mul_le_mul_of_nonneg_left hpoincare
        (show (0 : ℝ) ≤ 2 * lambda by positivity)
      exact add_le_add hmul hgrad
    _ = _ := by ring

/-- At the literal common scale `lambda * r² * s² = 1`, the cell-energy
identity bounds the massive corrector by `((2 + ν) * (2 / ν)) * s`. -/
theorem cellMassivePrimalMoment_le_commonScale_of_celiso
    {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda r : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) (hmr : (U.m : ℝ) = r)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν (FiniteCell.pair p (s • p)))
      ∂μ = 2 * s + s * d / 2) :
    cellMassivePrimalMoment U A μ ν hν (FiniteCell.pair p (s • p)) lambda ≤
      ((2 + ν) * (2 * ν⁻¹)) * s := by
  let X := cellGradientMoment U A μ ν hν (FiniteCell.pair p (s • p))
  have hgrad := cellGradientMoment_le_two_inv_nu_mul_of_celiso
    U A μ ν hν hνs hd hd1 p hp hceliso
  have hprimal := cellMassivePrimalMoment_le_two_add_nu_mul_cellGradient
    U A μ ν hν (FiniteCell.pair p (s • p)) hlambda
  rw [hmr] at hprimal
  have hX0 : 0 ≤ X := by
    dsimp [X]
    unfold cellGradientMoment
    exact integral_nonneg (fun a => sq_nonneg _)
  have hlr0 : 0 ≤ lambda * r ^ 2 := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hlr : lambda * r ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hlr0
    simpa only [mul_one, hscale] using hmul
  have hcoeff : 2 * lambda * r ^ 2 + ν ≤ 2 + ν := by nlinarith
  have hpr : cellMassivePrimalMoment U A μ ν hν
      (FiniteCell.pair p (s • p)) lambda ≤ (2 + ν) * X := by
    calc
      _ ≤ (2 * lambda * r ^ 2 + ν) * X := hprimal
      _ ≤ (2 + ν) * X := mul_le_mul_of_nonneg_right hcoeff hX0
  calc
    _ ≤ (2 + ν) * X := hpr
    _ ≤ (2 + ν) * ((2 * ν⁻¹) * s) := by
      apply mul_le_mul_of_nonneg_left hgrad
      positivity
    _ = _ := by ring

end
end SquareIce.CelisoDuality.AEChangingCellResidual


namespace SquareIce.CelisoDuality.AESaturatedFairLocalStatistics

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
open SquareIce.CelisoDuality.AESaturatedFairCelener
open TorusLimit

noncomputable section

local instance fairLocalStatisticsNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairLocalStatisticsNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance fairLocalStatisticsOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Fubini for the new potential moment on the common augmented law.  The
right side retains each raw phase's original environment law; it is not a fair
average of scalar-index data and no phase cancellation is asserted. -/
theorem augmentedPhaseCellPotentialMoment_eq_phase_integral
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellPotentialMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P =
      ∫ σ, cellPotentialMoment U (phaseJointCellDataMap B σ U 0)
        (D.π.prod (offsetLaw U)) ν hν P ∂phaseLaw := by
  unfold cellPotentialMoment
  exact integral_augmentedPhaseCellObservable_eq_phase_integral B U
    (fun g => Rect.vertexInner U (localPotential U ν hν g P).1
      (localPotential U ν hν g P).1)

/-- The exact matched-axis cell-energy input on the literal augmented law.
This is assembled from the existing fair response evaluation; it is not a new
`celiso` assumption and does not identify the augmented law with `jointLaw`. -/
theorem integral_fairMatchedAxis_cellCoarse
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (i : Fin 2) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    (∫ a, inner ℝ P (CelisoDuality.cellCoarse U
        ((augmentedPhaseJointCellDataMap B U 0).toFun a) ν hν P)
      ∂(law D).prod (offsetLaw U)) = 2 * s + s * d / 2 := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar B hN ν hν
  let d := AESaturatedFairPhysical.fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have henergy : fairLocalEnergy B hN ν hν P = 2 * s + s * d / 2 :=
    fairLocalEnergy_pair_axis_fairSbar B hs hreflect htrans hrev hN ν hν i
  rw [integral_augmentedPhaseCellCoarse_eq_fairCentreResponse]
  rw [← fairLocalEnergy_eq_fairCentreResponse]
  exact henergy

/-- Matched-axis potential control on the actual normalized phase-joint cell.
The radius is the literal square size `N`, and `d ≤ 1` remains an explicit
hypothesis. -/
theorem fairCellPotentialMoment_le_commonScale
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 1) (i : Fin 2) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    cellPotentialMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P ≤
      (2 * ν⁻¹) * (N : ℝ) ^ 2 * s := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar B hN ν hν
  let d := AESaturatedFairPhysical.fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hνs : ν ≤ s := AESaturatedFairPhysical.nu_le_fairSbar
    B hreflect htrans hN ν hν
  have hd : 0 ≤ d := AESaturatedFairPhysical.fairDefect_nonneg
    B hs hreflect htrans hN ν hν
  exact cellPotentialMoment_le_commonScale_of_celiso
    U (augmentedPhaseJointCellDataMap B U 0) ((law D).prod (offsetLaw U))
    ν hν hνs hd hd1 p hp (r := (N : ℝ)) (by rfl)
    (integral_fairMatchedAxis_cellCoarse B hs hreflect htrans hrev hN ν hν i)

/-- Exact massive-primal comparison for the actual fair matched datum.  The
bound contains both the Poincare mass term and the authentic fair defect. -/
theorem abs_fairCellMassivePrimalMoment_sub_celiso_le
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 1)
    {lambda : ℝ} (hlambda : 0 < lambda) (i : Fin 2) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    |cellMassivePrimalMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P lambda - (s - ν)| ≤
      2 * lambda * (N : ℝ) ^ 2 * cellGradientMoment U
        (augmentedPhaseJointCellDataMap B U 0) ((law D).prod (offsetLaw U))
        ν hν P + s * Real.sqrt d := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar B hN ν hν
  let d := AESaturatedFairPhysical.fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hνs : ν ≤ s := AESaturatedFairPhysical.nu_le_fairSbar
    B hreflect htrans hN ν hν
  have hd : 0 ≤ d := AESaturatedFairPhysical.fairDefect_nonneg
    B hs hreflect htrans hN ν hν
  exact abs_cellMassivePrimalMoment_sub_celiso_le
    U (augmentedPhaseJointCellDataMap B U 0) ((law D).prod (offsetLaw U))
    ν hν hνs hd hd1 p hp hlambda
    (integral_fairMatchedAxis_cellCoarse B hs hreflect htrans hrev hN ν hν i)

/-- Common-scale massive-primal bound using the actual matched `fairSbar` and
square radius.  The extra `1 ≤ fairSbar` and `fairDefect ≤ 1` assumptions are
visible; neither is inferred from the finite-cell construction. -/
theorem fairCellMassivePrimalMoment_le_commonScale
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hs1 : 1 ≤ AESaturatedFairPhysical.fairSbar B hN ν hν)
    (hd1 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hscale : lambda * (N : ℝ) ^ 2 *
      (AESaturatedFairPhysical.fairSbar B hN ν hν) ^ 2 = 1) (i : Fin 2) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    cellMassivePrimalMoment U (augmentedPhaseJointCellDataMap B U 0)
        ((law D).prod (offsetLaw U)) ν hν P lambda ≤
      ((2 + ν) * (2 * ν⁻¹)) * s := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar B hN ν hν
  let d := AESaturatedFairPhysical.fairDefect B hN ν hν
  let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have hp : ‖p‖ ^ 2 = 1 := nativeAxis_norm_sq i
  have hνs : ν ≤ s := AESaturatedFairPhysical.nu_le_fairSbar
    B hreflect htrans hN ν hν
  have hd : 0 ≤ d := AESaturatedFairPhysical.fairDefect_nonneg
    B hs hreflect htrans hN ν hν
  exact cellMassivePrimalMoment_le_commonScale_of_celiso
    U (augmentedPhaseJointCellDataMap B U 0) ((law D).prod (offsetLaw U))
    ν hν hνs hs1 hd hd1 p hp hlambda (Nat.cast_pos.mpr hN) hscale (by rfl)
    (integral_fairMatchedAxis_cellCoarse B hs hreflect htrans hrev hN ν hν i)

end
end SquareIce.CelisoDuality.AESaturatedFairLocalStatistics
