/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairResidual
import SquareIce.Components.AESaturatedFairMeanCellClient

/-!
# Nonempty augmented client of the evaluated fair residual bound

This is the existing dihedral-and-reversal-augmented finite-orbit model, with
its all-odd seed-saturated level-zero band, `N = 2` and `ν = 1`.  The client
checks nonnegativity and the evaluated upper bound for the original residual
on either axis.  It is not a client of the intended plane law.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairResidual.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairResidual
open TorusLimit

noncomputable section

local instance fairResidualClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The explicit augmented model gives a nonempty all-odd `N = 2`, unit-weight
client with positive matched fair energy and nonnegative, explicitly bounded
original residual second moments on both native axes. -/
theorem symmetricBand_zero_fairResidual_nonnegative_client (i : Axis) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 ≤ d ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    0 ≤ ν * (∫ a, (augmentedResidualZValue B (squareRect 2 hN) ν hν P i a 0) ^ 2
      ∂(law symmetricModel).prod (offsetLaw (squareRect 2 hN))) ∧
    ν * (∫ a, (augmentedResidualZValue B (squareRect 2 hN) ν hν P i a 0) ^ 2
      ∂(law symmetricModel).prod (offsetLaw (squareRect 2 hN))) ≤ s * d / 2 := by
  dsimp only
  have hd := AESaturatedFairPhysical.fairDefect_nonneg (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have he := fairLocalEnergy_pair_axis_fairSbar_pos (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have hr := fairResidual_secondMoment_nonneg_and_le (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i 0
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, hd, he, hr⟩

end
end SquareIce.CelisoDuality.AESaturatedFairResidual.Client
