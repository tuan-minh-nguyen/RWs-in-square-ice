/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairLocalStatistics
import SquareIce.Components.AESaturatedFairPhysicalClient

set_option maxHeartbeats 800000

/-!
# Nonempty conditional client of phase-joint potential statistics

The concrete dihedral/reversal-augmented model supplies a nonempty all-odd
finite-component band, seed saturation, positive matched energy and `1 ≤ s`.
At `N = 2`, `ν = 1` the common scale is `lambda = (4*s²)⁻¹`.  The remaining
`fairDefect ≤ 1` premise is kept as an explicit implication.  This finite-band
client is not the intended plane law and is not a small-cell asymptotic.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AESaturatedFairLocalStatistics.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairLocalStatistics
open TorusLimit

noncomputable section

local instance fairLocalStatisticsClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- A real nonzero compatible client.  Conditional on the authentic numerical
premise `d ≤ 1`, its potential is at most `8*s` and its common-scale massive
corrector energy is at most `6*s`. -/
theorem symmetricBand_zero_fairLocalStatistics_conditional_client (i : Fin 2) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    let lambda := (4 * s ^ 2)⁻¹
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    0 ≤ d ∧ 1 ≤ s ∧
    (d ≤ 1 →
      cellPotentialMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P ≤ 8 * s ∧
      cellMassivePrimalMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P lambda ≤ 6 * s) := by
  dsimp only
  let s := AESaturatedFairPhysical.fairSbar (symmetricBand 0)
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have he := fairLocalEnergy_pair_axis_fairSbar_pos (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have hd := AESaturatedFairPhysical.fairDefect_nonneg (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hs : 1 ≤ s := AESaturatedFairPhysical.nu_le_fairSbar (symmetricBand 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hscale : (4 * s ^ 2)⁻¹ * (2 : ℝ) ^ 2 * s ^ 2 = 1 := by
    field_simp [ne_of_gt hs0]
    norm_num
  refine ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, he, hd, hs, ?_⟩
  intro hd1
  constructor
  · have h := fairCellPotentialMoment_le_commonScale (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0)
      measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel
      measurePreserving_reverse_symmetricModel
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hd1 i
    norm_num at h ⊢
    exact h
  · have h := fairCellMassivePrimalMoment_le_commonScale (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0)
      measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel
      measurePreserving_reverse_symmetricModel
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hs hd1
      (lambda := (4 * s ^ 2)⁻¹) (inv_pos.mpr (by positivity)) hscale i
    norm_num at h ⊢
    exact h

end
end SquareIce.CelisoDuality.AESaturatedFairLocalStatistics.Client
