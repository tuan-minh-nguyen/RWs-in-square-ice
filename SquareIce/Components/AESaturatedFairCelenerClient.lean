/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairCelener
import SquareIce.Components.AESaturatedFairPhysicalClient

set_option maxHeartbeats 800000

/-!
# Nonempty finite-orbit client of the fair corrector estimate

The carrier, all-odd finite-component witness, saturated band, square and unit
cell weight are all concrete.  The matched local energy is strictly positive.
The remaining `fairDefect ≤ 1` premise is shown as an explicit implication,
not asserted as a proved numerical property of this finite-orbit example.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AESaturatedFairCelener.Client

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
open SquareIce.CelisoDuality.AESaturatedFairCelener
open TorusLimit

noncomputable section

/-- A concrete `N = 2`, unit-weight, all-odd seed-saturated client on the
explicit dihedral/reversal-augmented model.  The package is nonempty and its
matched local energy is nonzero independently of the final defect hypothesis. -/
theorem symmetricBand_zero_fairCelener_conditional_client (i : Fin 2) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := AESaturatedFairPhysical.fairSbar B hN ν hν
    let d := AESaturatedFairPhysical.fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    0 ≤ d ∧ 1 ≤ s ∧
    (d ≤ 1 →
      |ν * cellGradientMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P - (s - ν)| ≤
        s * Real.sqrt d) := by
  dsimp only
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
  have hs := AESaturatedFairPhysical.nu_le_fairSbar (symmetricBand 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  refine ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, he, hd, hs, ?_⟩
  intro hd1
  exact abs_fairCellGradientMoment_sub_celiso_le (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hd1 i

end
end SquareIce.CelisoDuality.AESaturatedFairCelener.Client
