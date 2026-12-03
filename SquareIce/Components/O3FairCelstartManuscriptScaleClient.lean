/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3FairCelstartManuscriptScale

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option warningAsError true

/-! Literal downstream elaboration client for the selected fair short-cycle
initial-energy input, together with the actual exceptional-event signature. -/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.Client

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open InfiniteVolume.NativeO3LocalMoments
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

#check @celstart_sourceTerm_le_log
#check @celstart_roughTerm_le_inv_sq
#check @div_le_mul_rpow_neg_of_div_ratio_lower
#check @exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale
#check @exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale
#check @measureReal_cumulativeCellConstantBetween_compl_le

noncomputable section

example
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (M : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (L : ℝ) (hL : 0 ≤ L)
    (hcutM : (M + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ 2)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hlarge : 2 < (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ κ)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hlog : 1 ≤ Real.log (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))))
    (hratio : (10 : ℝ)⁻¹ * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
        hNcell ν (by linarith))) ^ (6 / E.beta) ≤ R / r)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect Ncell hNcell
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite M) hNcell ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ N : ℕ, M < N ∧
      (2 : ℝ) ^ (N - M) < s ^ κ ∧ s ^ κ ≤ 2 * (2 : ℝ) ^ (N - M) ∧
      ∃ C : ℝ, 0 < C ∧
        (∫ a, dualCellEnergy U
          (anchoredAugmentedCellFaceData
            (cumulativeAugmentedFaceField D hfinite N) U a) ν (by linarith) P ∂law D) ≤
        meanCellDefect M₀ / 2 + C * (Real.log s / (ν * s) + (s ^ 2)⁻¹) := by
  exact exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale
    D E hradius hK hcross S hreflect htrans hrev M hNcell ν hν t hts p hp
    L hL hcutM κ hκ hlarge Cs hCs hsource hr hrR (10 : ℝ) (6 / E.beta)
    (by norm_num) (by
      field_simp [E.beta_pos.ne']
      norm_num) hlog hratio
    hmr hnr hmR hnR hcircuit

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Scale.Client
