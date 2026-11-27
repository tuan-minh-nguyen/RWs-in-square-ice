/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairPhysical
import SquareIce.Components.AESaturatedFairMeanCellClient

/-!
# Concrete nonempty client of the fair physical response identities

The client uses the explicit dihedral-and-reversal-augmented finite-orbit law,
its genuine all-odd level-zero dyadic band, `N = 2`, and unit cell weight.
The same AE finite-component witness supports the normalized response and the
strictly positive local energies. No identification with the intended plane
law, changing-scale smallness, or physical-response asymptotic is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairPhysical.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open TorusLimit

noncomputable section

/-- A genuinely nonempty `N = 2`, `ν = 1` fair normalized-cell client. All
scalar coefficients and both moments belong to the same band and matched datum. -/
theorem symmetricBand_zero_fairPhysical_nonzero_client (σ : Phase) (i : Fin 2) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    let R := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < qqFairScalar B hN ν hν ∧
    0 ≤ d ∧
    1 ≤ s ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    fairLocalEnergy B hN ν hν P = 2 * s + s * d / 2 ∧
    fairLocalDifference B hN ν hν P = s * d / 2 ∧
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) ν hν R +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) ν hν R := by
  dsimp only
  have hb := qqFairScalar_pos (symmetricBand 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hd := fairDefect_nonneg (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hs := nu_le_fairSbar (symmetricBand 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hep := fairLocalEnergy_pair_axis_fairSbar_pos (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have he := fairLocalEnergy_pair_axis_fairSbar (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have hdif := fairLocalDifference_pair_axis_fairSbar (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have henergy := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect
    σ (by norm_num) (0 : Axis)
  dsimp only at henergy
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0,
    hb, hd, hs, hep, he, hdif, henergy.1⟩

end
end SquareIce.CelisoDuality.AESaturatedFairPhysical.Client
