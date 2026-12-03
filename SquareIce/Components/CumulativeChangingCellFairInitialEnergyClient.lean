/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFairInitialEnergy

set_option warningAsError true
set_option autoImplicit false

/-! Literal signatures and one unit-cell consumer of the uniform fair
`celstart` estimate.  The geometric/source/model inputs are unchanged. -/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Client

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

#check @exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform
#check @exists_integral_fair_cumulativeNativeCoarseResponse_sub_le
#check @exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment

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
    (L : ℝ) (hL : 0 ≤ L) {Ncut₀ Ncut : ℕ} (hMN : Ncut₀ ≤ Ncut)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (N := 1) (by decide) ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (Ncut₀ + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (N := 1) (by decide) ν (by linarith))) ^ 2)
    (hcutN : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (N := 1) (by decide) ν (by linarith))) ^ 2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    (hcircuit : (33 : ℝ) ≤ 2 ^ Ncut₀) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect 1 (by decide)
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) (N := 1) (by decide) ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a, dualCellEnergy U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν (by linarith) P ∂law D) ≤
      meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          ((4 : ℝ) / 8) ^ (E.beta / 2)) := by
  dsimp only
  apply exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment
    D E hradius hK hcross S hreflect htrans hrev L hL hMN (Ncell := 1) (by decide)
    ν hν t hts p hp hcutM hcutN Cs hCs hsource (R := 8) (r := 4)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
    simpa only [dyadicScale_succ] using hcircuit

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy.Client
