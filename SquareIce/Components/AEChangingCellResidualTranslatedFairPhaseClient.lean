/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualTranslatedFairPhase
import SquareIce.Components.AEChangingCellResidualDihedralClient

/-!
# Nonzero compatible client of translated fair-phase reconstruction

The carrier is the existing explicitly dihedral-and-reversal-augmented
sixteen-sample orbit, not the unaugmented orbit and not an `E1` law.  The band
is the actual all-odd dyadic band at level zero.  Its positive integrated local
energy, the fixed-family fair conversion, and the original-RHS direct defect
are recorded together for one model, band, datum, square, and cell weight.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.Client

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
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open TorusLimit

noncomputable section

/-- Exact fixed-`σ` fair conversion for the actual all-odd level-zero dyadic
band on the augmented law. The integration variable is the independent `τ`. -/
theorem symmetricBand_zero_fixedPhase_fairPhase
    (σ : Phase) (hν : 0 < (1 : ℝ)) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    (∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw := by
  dsimp only
  exact integral_phaseCentreResponse_transposedSaturatedData_fixedPhase
    (symmetricBand 0) (symmetricBand_isSeedSaturated 0)
    measurePreserving_transpose_symmetricModel σ (by norm_num) 1 hν _

/-- Positive integrated local energy for the exact source band, followed by
its fixed-phase fair conversion and the direct defect with the original fair
right-hand side. No positive response, `celiso`, `qip`, or `E1` is inferred. -/
theorem symmetricBand_zero_pos_fairPhase_and_originalDefect
    (σ : Phase) (hν : 0 < (1 : ℝ)) (i : Axis) :
    let B := symmetricBand 0
    let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
      measurePreserving_transpose_symmetricModel σ
    let U := squareRect 2 (by norm_num)
    let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
      CelisoTranspose.SquareOrbit.e0
    0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P ∧
    (∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw ∧
    1 * (∫ a, (augmentedResidualZValue C U 1 hν
        (pairEquiv transposeDatumAxis P) i a 0) ^ 2
      ∂(law symmetricModel).prod (offsetLaw U)) ≤
      (∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw) -
        2 * inner ℝ CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0 := by
  dsimp only
  let B := symmetricBand 0
  let C := transposedSaturatedData B (symmetricBand_isSeedSaturated 0)
    measurePreserving_transpose_symmetricModel σ
  let U := squareRect 2 (by norm_num)
  let P := FiniteCell.pair CelisoTranspose.SquareOrbit.e0
    CelisoTranspose.SquareOrbit.e0
  have hpos : 0 < localGradientMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P +
      localResidualMoment U (phaseJointCellDataMap B σ U 0)
        (symmetricModel.π.prod (offsetLaw U)) 1 hν P := by
    have hclient := symmetricBand_zero_twoByTwo_localEnergy_and_transposedDefect
      σ hν i
    dsimp only at hclient
    exact hclient.1
  have hfair : (∫ τ, centreResponse symmetricModel.π (phaseObservable C τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ τ, centreResponse symmetricModel.π (phaseObservable B τ)
        (show (0 : ℕ) < 2 by norm_num) 1 hν P P ∂phaseLaw := by
    exact integral_phaseCentreResponse_transposedSaturatedData_fixedPhase
      B (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
      σ (by norm_num) 1 hν P
  have hdefect := _root_.SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.augmentedResidualZ_sq_le_originalPhaseCentreResponse
    B (symmetricBand_isSeedSaturated 0) measurePreserving_transpose_symmetricModel
    σ (show (0 : ℕ) < 2 by norm_num) 1 hν P i (0 : Lattice)
  exact ⟨hpos, hfair, hdefect⟩

end
end SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.Client

#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.Client.symmetricBand_zero_fixedPhase_fairPhase
#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.Client.symmetricBand_zero_pos_fairPhase_and_originalDefect
