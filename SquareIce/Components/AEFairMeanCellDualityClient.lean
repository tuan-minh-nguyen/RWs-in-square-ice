/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEFairMeanCellDuality
import SquareIce.Components.AEChangingCellResidualDihedralClient

/-!
# Nonempty augmented client of fair mean-cell duality

The common witness is the existing dihedral/reversal-augmented finite-component
law and its all-odd level-zero actual band.  The duality conclusions themselves
use none of that law's spatial invariance properties.  The client uses one
literal two-by-two joint cell, unit weight, and the existing positive physical
local-energy witness.  It is not a plane-law or changing-scale assertion.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFairMeanCellDuality.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open SquareIce.CelisoDuality.AEFairMeanCellDuality
open TorusLimit

noncomputable section

/-- All fair duality conclusions on the common explicit all-odd band, for any
positive square size and cell weight. -/
theorem symmetricBand_zero_fairMeanCellDuality
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    1 ≤ fairCentreResponse (symmetricBand 0) hN ν hν
        (pair CelisoTranspose.SquareOrbit.e0 0)
        (pair CelisoTranspose.SquareOrbit.e0 0) *
      fairCentreResponse (symmetricBand 0) hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) ∧
    0 < fairCentreResponse (symmetricBand 0) hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0) ∧
    ν ≤ (fairCentreResponse (symmetricBand 0) hN ν hν
        (pair 0 CelisoTranspose.SquareOrbit.e0)
        (pair 0 CelisoTranspose.SquareOrbit.e0))⁻¹ ∧
    1 ≤ ppFairScalar (symmetricBand 0) hN ν hν *
      qqFairScalar (symmetricBand 0) hN ν hν ∧
    0 < ppFairScalar (symmetricBand 0) hN ν hν ∧
    0 < qqFairScalar (symmetricBand 0) hN ν hν ∧
    qqFairScalar (symmetricBand 0) hN ν hν ≤ ν⁻¹ ∧
    ν ≤ (qqFairScalar (symmetricBand 0) hN ν hν)⁻¹ := by
  exact ⟨one_le_fairCentreResponse_pp00_mul_qq00 (symmetricBand 0) hN ν hν,
    fairCentreResponse_qq00_pos (symmetricBand 0) hN ν hν,
    nu_le_fairCentreResponse_qq00_inv (symmetricBand 0) hN ν hν,
    one_le_ppFairScalar_mul_qqFairScalar (symmetricBand 0) hN ν hν,
    ppFairScalar_pos_of_duality (symmetricBand 0) hN ν hν,
    qqFairScalar_pos_of_duality (symmetricBand 0) hN ν hν,
    qqFairScalar_zeroTrial_le (symmetricBand 0) hN ν hν,
    nu_le_qqFairScalar_inv (symmetricBand 0) hN ν hν⟩

/-- One nonempty, seed-saturated, finite-component `N = 2`, unit-weight client
with the existing positive normalized joint-cell energy and every fair
half-trace duality/sign/zero-trial conclusion on the same band. -/
theorem symmetricBand_zero_fairDuality_nonzero_client
    (σ : Phase) (hν : 0 < (1 : ℝ)) (a : Axis) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let U := squareRect 2 hN
    let R := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    Nonempty OddFaceIndex ∧
    (∀ i : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt i.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν R ∧
    0 ≤ 2 * (ppFairScalar B hN 1 hν * qqFairScalar B hN 1 hν - 1) ∧
    0 < ppFairScalar B hN 1 hν ∧
    0 < qqFairScalar B hN 1 hν ∧
    qqFairScalar B hN 1 hν ≤ 1 ∧
    1 ≤ (qqFairScalar B hN 1 hν)⁻¹ := by
  dsimp only
  have h := symmetricBand_zero_fairMeanCellDuality
    (show (0 : ℕ) < 2 by norm_num) 1 hν
  have henergy := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect σ hν a
  dsimp only at henergy
  have hqqle : qqFairScalar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num) 1 hν ≤ 1 := by
    simpa using h.2.2.2.2.2.2.1
  refine ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, symmetricBand_isSeedSaturated 0, henergy.1, ?_,
    h.2.2.2.2.1, h.2.2.2.2.2.1, hqqle, h.2.2.2.2.2.2.2⟩
  have hp := h.2.2.2.1
  linarith

end
end SquareIce.CelisoDuality.AEFairMeanCellDuality.Client
