/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentTranslation
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
Literal native clients for translated actual-cell second moments.

The finite-component witness is `actualOddFiniteField`, and the scalar cell
observable is the accepted coarse quadratic response.  The far signed
covariance estimate remains a hypothesis; no equal-energy or near-covariance
hypothesis is introduced.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open O3ActualCellSecondMomentTranslation
open SquareIce.CellAveraging

noncomputable section

variable (D : StationaryModel)
variable (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)

/-- The actual native coarse-cell second-moment budget on the explicit
cell-period grid is `N²` times its value at the base cell. -/
theorem native_actualCoarse_centeredSecondMomentBudget_periodicGrid
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    {N : ℕ} (x₀ : Lattice) (m₀ : ℝ) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cumulativeCellObservable_centeredSecondMomentBudget
        D (actualOddFiniteField D E hradius) Ncut σ U θ
        (cumulativeCellPeriodicGrid U (N := N) x₀)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) (fun _ => m₀) =
      (N : ℝ) ^ 2 *
        ∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          x₀ ω - m₀) ^ 2 ∂D.π := by
  exact cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid
    D (actualOddFiniteField D E hradius) Ncut σ U θ x₀
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) m₀

/-- Literal native near/far estimate on the translated periodic grid.  The
near part costs exactly the base coarse-cell centered second moment times
`(2*d+1)²`; the actual signed far covariance is not discharged. -/
theorem native_actualCoarse_centered_periodicGridAverage_sq_le_of_far_covariance
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (m₀ : ℝ) (d : ℕ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀) ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          x₀ ω - m₀) ^ 2 ∂D.π) * (2 * (d : ℝ) + 1) ^ 2 + B := by
  exact integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) m₀ d hB hfar

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslationClient
