/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellCovarianceTranslation
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Literal native clients for canonical covariance transport

The observable is the accepted `actualOddFiniteField`/`cellCoarse` quadratic
response.  Evenness of the displacement is the only geometric hypothesis;
`actualOddFiniteField` supplies the finite-component interface.  No periodic
grid, common-mean, far-pair, or second-moment-bound premise is introduced.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentTranslation
open O3ActualCellCovarianceTranslation
open SquareIce.CellAveraging

noncomputable section

variable (D : StationaryModel)
variable (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)

/-- Raw cross-moment transport for the literal native coarse response. -/
theorem native_actualCoarse_mul_translate_of_even
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (z : Lattice) (hz : EvenFace z) (x y : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω *
      cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) =
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (x - z) ω *
      cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (y - z) ω ∂D.π := by
  exact integral_cumulativeCellObservable_mul_translate_of_even
    D (actualOddFiniteField D E hradius) Ncut σ U θ
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) z hz x y

/-- The literal native canonical covariance at two anchors is exactly the
translated raw cross-moment minus the product of translated first moments.
The centers need not be zero and no sign of the covariance is discarded. -/
theorem native_actualCoarse_canonicalCovariance_eq_translated_raw_sub_mean_mul
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (z : Lattice) (hz : EvenFace z) (x y : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π) *
      (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) ∂D.π) =
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (x - z) ω *
      cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (y - z) ω ∂D.π) -
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (x - z) ω ∂D.π) *
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U (θ - offsetCast U z)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (y - z) ω ∂D.π) := by
  exact integral_cumulativeCellObservable_canonicalCovariance_eq_translated_raw_sub_mean_mul
    D (actualOddFiniteField D E hradius) Ncut σ U θ
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) z hz x y

end
end SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslationClient
