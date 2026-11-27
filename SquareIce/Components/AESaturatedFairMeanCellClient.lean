/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairMeanCell
import SquareIce.Components.AEChangingCellResidualDihedralClient

/-!
# Nonzero symmetricAugmented client of the fair four-block evaluation

All objects below use the separately constructed reversal/dihedral-augmented
probability law and its literal all-odd level-zero dyadic band. The original
anisotropic orbit is not used as a transpose-invariant client. There is no E1,
coherent-DLR, changing-scale, or physical-response assertion.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AESaturatedFairMeanCell.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralModel
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
open TorusLimit

noncomputable section

local instance aeSaturatedFairClientOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The explicit dihedral/reversal law discharges every invariance premise of
the normalized mean-cell evaluation on the actual all-odd saturated band. -/
theorem symmetricBand_zero_fairFourBlock_transposed
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fairFourBlock (transposedSaturatedData (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel σ)
      hN ν hν =
    evaluatedFourBlock (symmetricBand 0) hN ν hν := by
  exact fairFourBlock_transposedSaturatedData (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0) measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel measurePreserving_reverse_symmetricModel
    σ hN ν hν

/-- Positive normalized pure-flux response for the same explicit actual band,
finite square, and cell weight used in the four-block theorem. -/
theorem symmetricBand_zero_qqFairScalar_pos
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < qqFairScalar (symmetricBand 0) hN ν hν := by
  exact qqFairScalar_pos (symmetricBand 0) measurePreserving_reflect_symmetricModel
    measurePreserving_transpose_symmetricModel hN ν hν

/-- Exact fair-phase normalized local-energy transport on the single explicit
model. This is the fixed-band off-diagonal result, not a one-phase comparison. -/
theorem symmetricBand_zero_fairLocalEnergy_transposed
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalEnergy (transposedSaturatedData (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel σ)
      hN ν hν (pairEquiv transposeDatumAxis P) =
    fairLocalEnergy (symmetricBand 0) hN ν hν P := by
  exact fairLocalEnergy_transposedSaturatedData (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
    σ hN ν hν P

/-- The matching exact fair dual-residual transport, with its datum pairing
still present in the proof through `fairLocalDifference_eq_fairCentreResponse`. -/
theorem symmetricBand_zero_fairLocalDifference_transposed
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairLocalDifference (transposedSaturatedData (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel σ)
      hN ν hν (pairEquiv transposeDatumAxis P) =
    fairLocalDifference (symmetricBand 0) hN ν hν P := by
  exact fairLocalDifference_transposedSaturatedData (symmetricBand 0)
    (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
    σ hN ν hν P

/-- One shared finite-component witness supplies both saturated bands, one
common phase freezes the transposed representative, and the same two-by-two
normalized cell has positive qq response and positive genuine `F+R` local
energy. The energy datum is native `e0`; no scalar cell value is assumed. -/
theorem symmetricBand_zero_saturated_nonzero_client
    (σ : Phase) (i : Axis) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let U := squareRect 2 hN
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    B.IsSeedSaturated ∧ C.IsSeedSaturated ∧
    0 < qqFairScalar B hN ν hν ∧
    fairFourBlock C hN ν hν = evaluatedFourBlock B hN ν hν ∧
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) ν hν P +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) ν hν P := by
  dsimp only
  refine ⟨symmetricBand_isSeedSaturated 0,
    transposedSaturatedData_isSeedSaturated (symmetricBand 0)
      (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel σ,
    symmetricBand_zero_qqFairScalar_pos (by norm_num) 1 (by norm_num),
    symmetricBand_zero_fairFourBlock_transposed σ (by norm_num) 1 (by norm_num), ?_⟩
  have h := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect
    σ (by norm_num) i
  dsimp only at h
  exact h.1

end
end SquareIce.CelisoDuality.AESaturatedFairMeanCell.Client
