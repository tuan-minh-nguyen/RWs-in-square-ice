/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairNormalization
import SquareIce.Components.AESaturatedFairMeanCellClient

set_option maxHeartbeats 800000

/-!
# Nonempty augmented client of fair normalized-cell duality

The client uses the common all-odd finite-component witness on the explicit
reversal/dihedral-augmented law.  Its cell is the genuine `N = 2` square and
its weight is `ν = 1`; the positive energy is the actual fair `F+R` moment at
pure flux `e0`.  This finite-orbit model is not asserted to be the plane law.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairMeanCell.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open TorusLimit

noncomputable section

/-- A genuinely nonempty all-odd saturated `N = 2`, unit-weight client.  All
matrix coefficients and the positive fair local energy use the same common
finite-component witness and actual joint-cell data map. -/
theorem symmetricBand_zero_fairNormalization_client :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let hν : 0 < (1 : ℝ) := by norm_num
    Nonempty OddFaceIndex ∧
    (∀ i : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt i.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < fairLocalEnergy B hN 1 hν (pair 0 e0) ∧
    0 ≤ fairDefect B hN 1 hν ∧
    0 < ppFairScalar B hN 1 hν ∧
    0 < qqFairScalar B hN 1 hν ∧
    1 ≤ fairSbar B hN 1 hν ∧
    fairNormalizedMeanCellMatrix B hN 1 hν =
      fixedBandCelisoDiagonal (fairSbar B hN 1 hν) (fairDefect B hN 1 hν) ∧
    fairNormalizedMeanCellMatrix B hN 1 hν =
      Matrix.fromBlocks (fairFourBlock B hN 1 hν).pp (fairFourBlock B hN 1 hν).pq
        (fairFourBlock B hN 1 hν).qp (fairFourBlock B hN 1 hν).qq := by
  dsimp only
  have hnorm := fairNormalizedMeanCellMatrix_celiso_of_isSeedSaturated
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hpp := ppFairScalar_pos (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hmatrix := fairNormalizedMeanCellMatrix_eq_fairFourBlock
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have henergy : 0 < fairLocalEnergy (symmetricBand 0)
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) (pair 0 e0) := by
    rw [fairLocalEnergy_eq_fairCentreResponse,
      fairCentreResponse_qq00_eq_qqFairScalar (symmetricBand 0)
        (symmetricBand_isSeedSaturated 0)
        measurePreserving_reflect_symmetricModel
        measurePreserving_transpose_symmetricModel]
    exact qqFairScalar_pos (symmetricBand 0)
      measurePreserving_reflect_symmetricModel
      measurePreserving_transpose_symmetricModel
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, henergy,
    hnorm.1, hpp, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hmatrix⟩

end
end SquareIce.CelisoDuality.AESaturatedFairMeanCell.Client
