/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDihedralComparison
import SquareIce.Components.SaturatedActualPhaseReconstruction

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase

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
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open TorusLimit

noncomputable section

/-- All fixed-phase transposed representatives of one seed-saturated band have
exactly the same unphased value. The source-phase translation changes only the
affine seed labels, not the sum over the saturated odd-face family. -/
theorem value_transposedSaturatedData_of_isSeedSaturated
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    (transposedSaturatedData B hs htrans σ).value x ω =
      -B.value (swapPoint x) (transposeEnvironment ω) := by
  change ((B.phaseTransposedData htrans σ).reindex
    (transpositionSeedEquiv σ)).value x ω = _
  rw [AEActualBandData.value_reindex]
  unfold AEActualBandData.phaseTransposedData
  rw [AEActualBandData.value_transpose]
  exact congrArg Neg.neg
    (ComponentBandBridge.SaturatedActualPhase.Fields.value_phaseTranslatedData_of_isSeedSaturated
      B hs σ (transpositionAnchorDisplacement σ) (swapPoint x)
        (transposeEnvironment ω))

/-- The genuinely off-diagonal translated-reconstruction identity. Unlike the
existing diagonal conversion, this compares the representative frozen at `σ`
on an arbitrary integration phase `τ` with the representative frozen at `τ`. -/
theorem phaseValue_transposedSaturatedData_offDiagonal
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ τ : Phase) (x : Lattice) (ω : Environment) :
    (transposedSaturatedData B hs htrans σ).phaseValue τ x ω =
      (transposedSaturatedData B hs htrans τ).phaseValue τ x ω := by
  unfold AEActualBandData.phaseValue
  rw [value_transposedSaturatedData_of_isSeedSaturated,
    value_transposedSaturatedData_of_isSeedSaturated]

/-- Off-diagonal equality of the complete phase observables. -/
theorem phaseObservable_transposedSaturatedData_offDiagonal
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ τ : Phase) :
    phaseObservable (transposedSaturatedData B hs htrans σ) τ =
      phaseObservable (transposedSaturatedData B hs htrans τ) τ := by
  funext x ω
  exact phaseValue_transposedSaturatedData_offDiagonal B hs htrans σ τ x ω

/-- The fixed-phase fair response equals the original band's fair response.
The proof uses the off-diagonal reconstructed-value identity followed by the
existing exact conversion at the integration phase `τ`; it does not replace a
fixed band by a phase-diagonal family. -/
theorem integral_phaseCentreResponse_transposedSaturatedData_fixedPhase
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ τ, centreResponse D.π
        (phaseObservable (transposedSaturatedData B hs htrans σ) τ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis P) ∂phaseLaw) =
      ∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P P ∂phaseLaw := by
  apply integral_congr_ae
  exact ae_of_all _ (fun τ => by
    dsimp only
    rw [phaseObservable_transposedSaturatedData_offDiagonal B hs htrans σ τ]
    exact centreResponse_transposedSaturatedData B hs htrans τ hN ν hν P P)

/-- The direct defect on the fixed transposed representative, now with the
original band's fair-phase right-hand side and no separate `hfair` premise. -/
theorem augmentedResidualZ_sq_le_originalPhaseCentreResponse
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue (transposedSaturatedData B hs htrans σ)
        (squareRect N hN) ν hν (pairEquiv transposeDatumAxis P) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ τ, centreResponse D.π (phaseObservable B τ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  exact DihedralComparison.augmentedResidualZ_sq_le_originalPhaseCentreResponse_of_fairPhase
    B hs htrans σ hN ν hν P i x
      (integral_phaseCentreResponse_transposedSaturatedData_fixedPhase
        B hs htrans σ hN ν hν P)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase

#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.value_transposedSaturatedData_of_isSeedSaturated
#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.phaseValue_transposedSaturatedData_offDiagonal
#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.integral_phaseCentreResponse_transposedSaturatedData_fixedPhase
#print axioms SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase.augmentedResidualZ_sq_le_originalPhaseCentreResponse
