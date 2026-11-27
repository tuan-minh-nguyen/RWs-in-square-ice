/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairLocalMass
import SquareIce.Components.AESaturatedFairPhysicalClient

/-!
# Nonempty client of the phase-joint local mass package

The carrier is the genuine dihedral/reversal-augmented finite-orbit model and
the band is its actual all-odd saturated level-zero band.  At `N = 2`,
`nu = 1`, the common-scale mass is the actual
`lambda = (4 * fairSbar^2)^-1`, not a generic unrelated scale parameter.

The residual/seam/transverse identity and current bound are unconditional.
The `fairDefect <= 1` requirement of `celener` is retained as an explicit
implication for the gradient, potential and massive-primal bounds.  This is a
fixed-cell client, not the intended plane law or a changing-scale result.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AESaturatedFairLocalMass.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AEChangingCellResidual.ResidualSemantics
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
  (fairLocalEnergy fairLocalDifference fairLocalEnergy_eq_fairCentreResponse
    fairLocalDifference_eq_fairCentreResponse)
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairCelener
open SquareIce.CelisoDuality.AESaturatedFairLocalMass
open TorusLimit

set_option maxHeartbeats 800000

noncomputable section

/-- A nonzero, genuinely AE finite-component client.  Every numerical scalar
is built from the same matched band, cell and unit cell weight. -/
theorem symmetricBand_zero_localMass_conditional_client
    (i : Fin 2) (x : Lattice) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    let lambda := (4 * s ^ 2)⁻¹
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    0 < s ∧ 0 ≤ d ∧ 1 ≤ s ∧
    0 < lambda ∧
    lambda * (2 : ℝ) ^ 2 * s ^ 2 = 1 ∧
    ν * augmentedResidualFullSq B U ν hν P x = s * d ∧
    8 * ν * augmentedResidualCurrentSq B U ν hν P x ≤ 8 * s * d ∧
    (d ≤ 1 →
      cellGradientMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P ≤
        (2 * ν⁻¹) * s ∧
      cellPotentialMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P ≤
        (2 : ℝ) ^ 2 * ((2 * ν⁻¹) * s) ∧
      cellMassivePrimalMoment U (augmentedPhaseJointCellDataMap B U 0)
          ((law symmetricModel).prod (offsetLaw U)) ν hν P lambda ≤
        ((2 + ν) * (2 * ν⁻¹)) * s) := by
  dsimp only
  have he := fairLocalEnergy_pair_axis_fairSbar_pos (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have hspos := fairSbar_pos (symmetricBand 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hs1 : 1 ≤ fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
      1 (by norm_num) := by
    exact nu_le_fairSbar (symmetricBand 0)
      measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hd := fairDefect_nonneg (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hlambda : 0 < (4 * (fairSbar (symmetricBand 0)
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2)⁻¹ := by
    positivity
  have hscale : (4 * (fairSbar (symmetricBand 0)
        (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2)⁻¹ *
      (2 : ℝ) ^ 2 * (fairSbar (symmetricBand 0)
        (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2 = 1 := by
    have hs0 : fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
        1 (by norm_num) ≠ 0 := ne_of_gt hspos
    field_simp [hs0]
    ring
  have hfull := nu_mul_fairMatchedResidualFullSq (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i x
  have hcurrent := eight_nu_mul_fairMatchedResidualCurrentSq_le (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i x
  dsimp only at he hfull hcurrent
  refine ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0,
    he, hspos, hd, hs1, hlambda, hscale, hfull, hcurrent, ?_⟩
  intro hd1
  have hg := fairMatchedCellGradientMoment_le_two_inv_nu_mul (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hd1 i
  have hp := fairMatchedCellPotentialMoment_le_commonScale (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hd1 i
  have hpr := fairMatchedCellMassivePrimalMoment_le_commonScale (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) hd1 hs1 i hlambda hscale
  dsimp only at hg hp hpr
  exact ⟨hg, hp, hpr⟩

end
end SquareIce.CelisoDuality.AESaturatedFairLocalMass.Client
