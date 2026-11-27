/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFixedBandNormalization
import SquareIce.Components.AENormalizedMeanCellFixedBandClient

/-!
# Nonempty augmented client of the fixed-band diagonal normalization

The client is the explicitly dihedral-and-reversal-augmented finite-orbit law,
with its genuine all-odd level-zero actual dyadic band.  It has `N = 2`,
`ν = 1`, a nonempty mark type, the original AE finite-component field and
positive local energy.  It is not identified with the intended plane DKKLM
law, and the fixed-band conclusion is not the changing-scale `celiso` theorem.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedSameField.Client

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
open TorusLimit

noncomputable section

/-- The concrete nonempty, positive-energy, two-by-two normalized client. -/
theorem symmetricBand_zero_fixedBand_celiso_nonzero_client
    (σ : Phase) (hν : 0 < (1 : ℝ)) (a : Axis) :
    let B := symmetricBand 0
    let U := squareRect 2 (by norm_num)
    let R := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    Nonempty OddFaceIndex ∧
    (∀ i : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt i.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R ∧
    0 ≤ fixedBandDefect symmetricModel.π B σ
      (show (0 : ℕ) < 2 by norm_num) 1 hν ∧
    0 < normalizedMeanCellQQBlock symmetricModel.π B σ
      (show (0 : ℕ) < 2 by norm_num) 1 hν 0 0 ∧
    1 ≤ fixedBandSbar symmetricModel.π B σ
      (show (0 : ℕ) < 2 by norm_num) 1 hν ∧
    normalizedMeanCellMatrix symmetricModel.π B σ
      (show (0 : ℕ) < 2 by norm_num) 1 hν =
      fixedBandCelisoDiagonal
        (fixedBandSbar symmetricModel.π B σ
          (show (0 : ℕ) < 2 by norm_num) 1 hν)
        (fixedBandDefect symmetricModel.π B σ
          (show (0 : ℕ) < 2 by norm_num) 1 hν) := by
  dsimp only
  have hnorm := normalizedMeanCellMatrix_celiso_of_isSeedSaturated
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel
    measurePreserving_reverse_symmetricModel
    σ (show (0 : ℕ) < 2 by norm_num) 1 hν
  have henergy := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect σ hν a
  dsimp only at henergy
  exact ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, henergy.1,
    hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2⟩

end
end SquareIce.CelisoDuality.AESaturatedSameField.Client
