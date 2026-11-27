/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefectScalar
import SquareIce.Components.AESaturatedFairPhysical
import SquareIce.Components.AESaturatedFairMeanCellClient

set_option maxHeartbeats 800000

/-!
# Exact seam and transverse remainders for the direct residual

This overlay keeps the original physical residual and records the two
nonnegative terms discarded before its matched fair-defect estimate.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical

noncomputable section

local instance semanticNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance semanticNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance semanticOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Horizontal seam mismatch, with the original cell boundary terms. -/
def augmentedSeamZeroSqGap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
    (1 / 4 : ℝ) *
      (localDifference U ν hν (augmentedPhaseCellFaceData B U a x) P
          (Sum.inl (gridHEdge U a.2 x)) -
        localDifference U ν hν
          (augmentedPhaseCellFaceData B U a (x - step 1)) P
          (Sum.inl (cellTopHEdge U a.2 x))) ^ 2
  else 0

/-- Vertical seam mismatch, with the original right-boundary term. -/
def augmentedSeamOneSqGap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
    (1 / 4 : ℝ) *
      (localDifference U ν hν (augmentedPhaseCellFaceData B U a x) P
          (Sum.inr (gridVEdge U a.2 x)) -
        localDifference U ν hν
          (augmentedPhaseCellFaceData B U a (x - step 0)) P
          (Sum.inr (cellRightVEdge U a.2 x))) ^ 2
  else 0

/-- The horizontal pointwise squaring loss is exactly the seam mismatch. -/
theorem augmentedIncidentZeroSqData_sub_residual_sq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedIncidentZeroSqData B U ν hν P a x -
        (augmentedResidualZValue B U ν hν P 0 a x) ^ 2 =
      augmentedSeamZeroSqGap B U ν hν P a x := by
  unfold augmentedIncidentZeroSqData augmentedResidualZValue
    augmentedSeamZeroSqGap augmentedPhaseCellFaceData phaseCellFaceData
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate (N := U.n) a.2.2 x.2 = 0
  · have hw : Rect.coordWeight U.n (gridHEdge U a.2 x).2 = 1 / 2 := by
      simp [Rect.coordWeight, gridHEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 = 1 / 2 := by
      simp [Rect.coordWeight, cellTopHEdge]
    simp only [hb, if_pos, hw, ht, gluedCellData, gluedCellHorizontalData,
      tiledIncidentZeroSqData, localDifference, cellGradientData, cellResidualData]
    ring
  · simp only [hb, if_false, gluedCellData, gluedCellHorizontalData,
      tiledIncidentZeroSqData, localDifference, cellGradientData, cellResidualData]
    have hw : Rect.coordWeight U.n (gridHEdge U a.2 x).2 = 1 :=
      coordWeight_localVertex_eq_one a.2.2 x.2 hb
    rw [hw]
    ring

/-- The vertical pointwise squaring loss is exactly the seam mismatch. -/
theorem augmentedIncidentOneSqData_sub_residual_sq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedIncidentOneSqData B U ν hν P a x -
        (augmentedResidualZValue B U ν hν P 1 a x) ^ 2 =
      augmentedSeamOneSqGap B U ν hν P a x := by
  unfold augmentedIncidentOneSqData augmentedResidualZValue
    augmentedSeamOneSqGap augmentedPhaseCellFaceData phaseCellFaceData
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate (N := U.m) a.2.1 x.1 = 0
  · have hw : Rect.coordWeight U.m (gridVEdge U a.2 x).1 = 1 / 2 := by
      simp [Rect.coordWeight, gridVEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 = 1 / 2 := by
      simp [Rect.coordWeight, cellRightVEdge]
    simp only [hb, if_pos, hw, ht, gluedCellData, gluedCellVerticalData,
      tiledIncidentOneSqData, localDifference, cellGradientData, cellResidualData]
    ring
  · simp only [hb, if_false, gluedCellData, gluedCellVerticalData,
      tiledIncidentOneSqData, localDifference, cellGradientData, cellResidualData]
    have hw : Rect.coordWeight U.m (gridVEdge U a.2 x).1 = 1 :=
      coordWeight_localVertex_eq_one a.2.1 x.1 hb
    rw [hw]
    ring

lemma augmentedSeamZeroSqGap_nonneg {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    0 ≤ augmentedSeamZeroSqGap B U ν hν P a x := by
  unfold augmentedSeamZeroSqGap
  split_ifs <;> positivity

lemma augmentedSeamOneSqGap_nonneg {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    0 ≤ augmentedSeamOneSqGap B U ν hν P a x := by
  unfold augmentedSeamOneSqGap
  split_ifs <;> positivity

/-- Transverse energy omitted by the horizontal directional estimate. -/
def augmentedHorizontalTransverseEnergy {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω) : ℝ :=
  (Rect.area U)⁻¹ * Rect.verticalEnergy U
    (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)

/-- Transverse energy omitted by the vertical directional estimate. -/
def augmentedVerticalTransverseEnergy {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω) : ℝ :=
  (Rect.area U)⁻¹ * Rect.horizontalEnergy U
    (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)

lemma norm_sq_sub_area_inv_horizontalEnergy (U : Rect) (F : Rect.EdgeField U) :
    ‖F‖ ^ 2 - (Rect.area U)⁻¹ * Rect.horizontalEnergy U F =
      (Rect.area U)⁻¹ * Rect.verticalEnergy U F := by
  rw [Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  ring

lemma norm_sq_sub_area_inv_verticalEnergy (U : Rect) (F : Rect.EdgeField U) :
    ‖F‖ ^ 2 - (Rect.area U)⁻¹ * Rect.verticalEnergy U F =
      (Rect.area U)⁻¹ * Rect.horizontalEnergy U F := by
  rw [Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
  ring

lemma integrable_augmentedSeamZeroSqGap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Integrable (fun a => augmentedSeamZeroSqGap B U ν hν P a x)
      ((law D).prod (offsetLaw U)) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 0 x
  have hiI := integrable_augmentedIncidentZeroSqData B U ν hν P x
  have heq : (fun a => augmentedSeamZeroSqGap B U ν hν P a x) =
      (fun a => augmentedIncidentZeroSqData B U ν hν P a x -
        (augmentedResidualZValue B U ν hν P 0 a x) ^ 2) := by
    funext a
    exact (augmentedIncidentZeroSqData_sub_residual_sq B U ν hν P a x).symm
  rw [heq]
  exact hiI.sub hiZ

lemma integrable_augmentedSeamOneSqGap {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    Integrable (fun a => augmentedSeamOneSqGap B U ν hν P a x)
      ((law D).prod (offsetLaw U)) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 1 x
  have hiI := integrable_augmentedIncidentOneSqData B U ν hν P x
  have heq : (fun a => augmentedSeamOneSqGap B U ν hν P a x) =
      (fun a => augmentedIncidentOneSqData B U ν hν P a x -
        (augmentedResidualZValue B U ν hν P 1 a x) ^ 2) := by
    funext a
    exact (augmentedIncidentOneSqData_sub_residual_sq B U ν hν P a x).symm
  rw [heq]
  exact hiI.sub hiZ

lemma integrable_augmentedHorizontalTransverseEnergy {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (augmentedHorizontalTransverseEnergy B U ν hν P) (law D) := by
  exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
    (μ := law D) (fun g => (Rect.area U)⁻¹ * Rect.verticalEnergy U
      (localDifference U ν hν g P)))

lemma integrable_augmentedVerticalTransverseEnergy {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (augmentedVerticalTransverseEnergy B U ν hν P) (law D) := by
  exact ((augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
    (μ := law D) (fun g => (Rect.area U)⁻¹ * Rect.horizontalEnergy U
      (localDifference U ν hν g P)))

/-- Exact horizontal residual decomposition before any matched-cell input. -/
theorem integral_residual_add_seam_add_transverse_eq_localDifference_zero
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedSeamZeroSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law D) =
    ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 0 x
  have hiI := integrable_augmentedIncidentZeroSqData B U ν hν P x
  have hiG := integrable_augmentedSeamZeroSqGap B U ν hν P x
  have hiT := integrable_augmentedHorizontalTransverseEnergy B U ν hν P
  have hiN : Integrable (fun a => ‖localDifference U ν hν
      (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2) (law D) :=
    (augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
      (fun g => ‖localDifference U ν hν g P‖ ^ 2)
  have hZ : (∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) =
      (∫ a, augmentedIncidentZeroSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) -
      ∫ a, augmentedSeamZeroSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U) := by
    calc
      _ = ∫ a, (augmentedIncidentZeroSqData B U ν hν P a x -
          augmentedSeamZeroSqGap B U ν hν P a x)
          ∂(law D).prod (offsetLaw U) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun a => by
          have h := augmentedIncidentZeroSqData_sub_residual_sq B U ν hν P a x
          linarith)
      _ = _ := integral_sub hiI hiG
  have hI : (∫ a, augmentedIncidentZeroSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) =
      (∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U)) -
      ∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law D := by
    calc
      _ = (Rect.area U)⁻¹ * ∫ a, Rect.horizontalEnergy U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D :=
        integral_augmentedIncidentZeroSqData B hs U ν hν P x
      _ = ∫ a, (Rect.area U)⁻¹ * Rect.horizontalEnergy U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
        rw [integral_const_mul]
      _ = ∫ a, (‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2 -
          augmentedHorizontalTransverseEnergy B U ν hν P a) ∂law D := by
        apply integral_congr_ae
        exact ae_of_all _ (fun a => by
          unfold augmentedHorizontalTransverseEnergy
          have h := norm_sq_sub_area_inv_horizontalEnergy U
            (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)
          dsimp only
          linarith)
      _ = (∫ a, ‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2
          ∂law D) - ∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law D :=
        integral_sub hiN hiT
      _ = _ := by
        rw [integral_augmentedPhaseCellObservable_atZero_eq_fixedOffset B hs U
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)]
  rw [hZ, hI]
  ring

/-- Exact vertical residual decomposition before any matched-cell input. -/
theorem integral_residual_add_seam_add_transverse_eq_localDifference_one
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (x : Lattice) :
    (∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedSeamOneSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law D) =
    ∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq B U ν hν P 1 x
  have hiI := integrable_augmentedIncidentOneSqData B U ν hν P x
  have hiG := integrable_augmentedSeamOneSqGap B U ν hν P x
  have hiT := integrable_augmentedVerticalTransverseEnergy B U ν hν P
  have hiN : Integrable (fun a => ‖localDifference U ν hν
      (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2) (law D) :=
    (augmentedPhaseCellDataFixedMap B U 0 0).integrable_comp
      (fun g => ‖localDifference U ν hν g P‖ ^ 2)
  have hZ : (∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) =
      (∫ a, augmentedIncidentOneSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) -
      ∫ a, augmentedSeamOneSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U) := by
    calc
      _ = ∫ a, (augmentedIncidentOneSqData B U ν hν P a x -
          augmentedSeamOneSqGap B U ν hν P a x)
          ∂(law D).prod (offsetLaw U) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun a => by
          have h := augmentedIncidentOneSqData_sub_residual_sq B U ν hν P a x
          linarith)
      _ = _ := integral_sub hiI hiG
  have hI : (∫ a, augmentedIncidentOneSqData B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) =
      (∫ a, ‖localDifference U ν hν (augmentedPhaseCellFaceData B U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U)) -
      ∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law D := by
    calc
      _ = (Rect.area U)⁻¹ * ∫ a, Rect.verticalEnergy U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D :=
        integral_augmentedIncidentOneSqData B hs U ν hν P x
      _ = ∫ a, (Rect.area U)⁻¹ * Rect.verticalEnergy U
          (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P) ∂law D := by
        rw [integral_const_mul]
      _ = ∫ a, (‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2 -
          augmentedVerticalTransverseEnergy B U ν hν P a) ∂law D := by
        apply integral_congr_ae
        exact ae_of_all _ (fun a => by
          unfold augmentedVerticalTransverseEnergy
          have h := norm_sq_sub_area_inv_verticalEnergy U
            (localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P)
          dsimp only
          linarith)
      _ = (∫ a, ‖localDifference U ν hν (phaseCellFaceData B a.2 U 0 0 a.1) P‖ ^ 2
          ∂law D) - ∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law D :=
        integral_sub hiN hiT
      _ = _ := by
        rw [integral_augmentedPhaseCellObservable_atZero_eq_fixedOffset B hs U
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)]
  rw [hZ, hI]
  ring


lemma augmentedHorizontalTransverseEnergy_nonneg {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω) :
    0 ≤ augmentedHorizontalTransverseEnergy B U ν hν P a := by
  exact mul_nonneg (inv_nonneg.mpr (Rect.area_pos U).le)
    (Rect.verticalEnergy_nonneg U _)

lemma augmentedVerticalTransverseEnergy_nonneg {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω) :
    0 ≤ augmentedVerticalTransverseEnergy B U ν hν P a := by
  exact mul_nonneg (inv_nonneg.mpr (Rect.area_pos U).le)
    (Rect.horizontalEnergy_nonneg U _)

/-- The matched horizontal fair defect is the sum of its three native terms. -/
theorem matched_fairDefect_eq_weighted_residual_seam_transverse_zero
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (j : Fin 2) (x : Lattice) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] j
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    ν * ((∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedSeamZeroSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law D)) =
      s * d / 2 := by
  dsimp only
  have hdecomp := integral_residual_add_seam_add_transverse_eq_localDifference_zero
    B hs (squareRect N hN) ν hν
    (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
      (AESaturatedFairPhysical.fairSbar B hN ν hν •
        ![AEObservableResponse.e0, AEObservableResponse.e1] j)) x
  have hdif := fairLocalDifference_pair_axis_fairSbar B hs hreflect htrans hrev
    hN ν hν j
  rw [fairLocalDifference_eq_fairCentreResponse] at hdif
  have hE : ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
      (augmentedPhaseCellFaceData B (squareRect N hN) a 0)
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j))‖ ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
    rw [nu_mul_integral_augmentedLocalDifference_eq_phaseCentreResponse_sub_datum]
    simpa only [fairCentreResponse] using hdif
  calc
    _ = ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) _‖ ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) := by rw [hdecomp]
    _ = _ := hE

/-- The matched vertical fair defect is the sum of its three native terms. -/
theorem matched_fairDefect_eq_weighted_residual_seam_transverse_one
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (j : Fin 2) (x : Lattice) :
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] j
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    ν * ((∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedSeamOneSqGap B U ν hν P a x
        ∂(law D).prod (offsetLaw U)) +
      (∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law D)) =
      s * d / 2 := by
  dsimp only
  have hdecomp := integral_residual_add_seam_add_transverse_eq_localDifference_one
    B hs (squareRect N hN) ν hν
    (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
      (AESaturatedFairPhysical.fairSbar B hN ν hν •
        ![AEObservableResponse.e0, AEObservableResponse.e1] j)) x
  have hdif := fairLocalDifference_pair_axis_fairSbar B hs hreflect htrans hrev
    hN ν hν j
  rw [fairLocalDifference_eq_fairCentreResponse] at hdif
  have hE : ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
      (augmentedPhaseCellFaceData B (squareRect N hN) a 0)
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j))‖ ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
    rw [nu_mul_integral_augmentedLocalDifference_eq_phaseCentreResponse_sub_datum]
    simpa only [fairCentreResponse] using hdif
  calc
    _ = ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedPhaseCellFaceData B (squareRect N hN) a 0) _‖ ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) := by rw [hdecomp]
    _ = _ := hE

/-- Strict horizontal residual mass is a sufficient strict-defect witness. -/
theorem fairDefect_pos_of_residual_integral_pos_zero
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (j : Fin 2) (x : Lattice)
    (hpos : 0 < ∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j))
      0 a x) ^ 2 ∂(law D).prod (offsetLaw (squareRect N hN))) :
    0 < AESaturatedFairPhysical.fairDefect B hN ν hν := by
  have hdecomp := matched_fairDefect_eq_weighted_residual_seam_transverse_zero
    B hs hreflect htrans hrev hN ν hν j x
  dsimp only at hdecomp
  have hG : 0 ≤ ∫ a, augmentedSeamZeroSqGap B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j)) a x
      ∂(law D).prod (offsetLaw (squareRect N hN)) :=
    integral_nonneg (fun a => augmentedSeamZeroSqGap_nonneg B (squareRect N hN)
      ν hν _ a x)
  have hT : 0 ≤ ∫ a, augmentedHorizontalTransverseEnergy B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j)) a
      ∂law D :=
    integral_nonneg (augmentedHorizontalTransverseEnergy_nonneg _ _ _ _ _)
  have hsbar := AESaturatedFairPhysical.fairSbar_pos B hreflect htrans hN ν hν
  have hsum : 0 < AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
    rw [← hdecomp]
    exact mul_pos hν (by linarith)
  by_contra hd
  have hd0 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 0 := le_of_not_gt hd
  have hm : AESaturatedFairPhysical.fairSbar B hN ν hν *
      AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsbar.le hd0
  linarith

/-- Strict vertical residual mass is a sufficient strict-defect witness. -/
theorem fairDefect_pos_of_residual_integral_pos_one
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving TorusLimit.transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (j : Fin 2) (x : Lattice)
    (hpos : 0 < ∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j))
      1 a x) ^ 2 ∂(law D).prod (offsetLaw (squareRect N hN))) :
    0 < AESaturatedFairPhysical.fairDefect B hN ν hν := by
  have hdecomp := matched_fairDefect_eq_weighted_residual_seam_transverse_one
    B hs hreflect htrans hrev hN ν hν j x
  dsimp only at hdecomp
  have hG : 0 ≤ ∫ a, augmentedSeamOneSqGap B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j)) a x
      ∂(law D).prod (offsetLaw (squareRect N hN)) :=
    integral_nonneg (fun a => augmentedSeamOneSqGap_nonneg B (squareRect N hN)
      ν hν _ a x)
  have hT : 0 ≤ ∫ a, augmentedVerticalTransverseEnergy B (squareRect N hN) ν hν
      (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] j)
        (AESaturatedFairPhysical.fairSbar B hN ν hν • ![AEObservableResponse.e0, AEObservableResponse.e1] j)) a
      ∂law D := by
    apply integral_nonneg
    exact augmentedVerticalTransverseEnergy_nonneg _ _ _ _ _
  have hsbar := AESaturatedFairPhysical.fairSbar_pos B hreflect htrans hN ν hν
  have hsum : 0 < AESaturatedFairPhysical.fairSbar B hN ν hν * AESaturatedFairPhysical.fairDefect B hN ν hν / 2 := by
    rw [← hdecomp]
    exact mul_pos hν (by linarith)
  by_contra hd
  have hd0 : AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 0 := le_of_not_gt hd
  have hm : AESaturatedFairPhysical.fairSbar B hN ν hν *
      AESaturatedFairPhysical.fairDefect B hN ν hν ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsbar.le hd0
  linarith


namespace Client

/-- Both matched residual decompositions on the common augmented finite law. -/
theorem symmetricBand_zero_matched_residual_semantics_client
    (j : Fin 2) (x : Lattice) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by norm_num
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] j
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    Nonempty OddFaceIndex ∧
    (∀ k : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt k.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < s ∧
    0 ≤ d ∧
    ν * ((∫ a, (augmentedResidualZValue B U ν hν P 0 a x) ^ 2
        ∂(law symmetricModel).prod (offsetLaw U)) +
      (∫ a, augmentedSeamZeroSqGap B U ν hν P a x
        ∂(law symmetricModel).prod (offsetLaw U)) +
      (∫ a, augmentedHorizontalTransverseEnergy B U ν hν P a ∂law symmetricModel)) =
      s * d / 2 ∧
    ν * ((∫ a, (augmentedResidualZValue B U ν hν P 1 a x) ^ 2
        ∂(law symmetricModel).prod (offsetLaw U)) +
      (∫ a, augmentedSeamOneSqGap B U ν hν P a x
        ∂(law symmetricModel).prod (offsetLaw U)) +
      (∫ a, augmentedVerticalTransverseEnergy B U ν hν P a ∂law symmetricModel)) =
      s * d / 2 := by
  dsimp only
  have hpos := AESaturatedFairPhysical.fairSbar_pos (symmetricBand 0)
    measurePreserving_reflect_symmetricModel measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hd := AESaturatedFairPhysical.fairDefect_nonneg (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0) measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have h0 := matched_fairDefect_eq_weighted_residual_seam_transverse_zero
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel (show (0 : ℕ) < 2 by norm_num)
    1 (by norm_num) j x
  have h1 := matched_fairDefect_eq_weighted_residual_seam_transverse_one
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel (show (0 : ℕ) < 2 by norm_num)
    1 (by norm_num) j x
  dsimp only at h0 h1
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, hpos, hd, h0, h1⟩

end Client
end
end SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics
