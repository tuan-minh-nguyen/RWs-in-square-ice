/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellCovariancePair
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Literal native client for pairwise actual-cell covariance

Both centers below are definitionally the means of the corresponding
`actualOddFiniteField`/`cellCoarse` observables.  Thus no mean identification or
periodic translation premise is added.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellCovariancePair

noncomputable section

/-- The squared raw covariance of two literal native coarse responses is at most
the product of their raw variances.  The two means are allowed to differ and
need not vanish. -/
theorem native_actualCoarse_rawCovariance_sq_le_variance_mul_variance
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x y : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ((∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω *
        cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) -
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π) *
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π)) ^ 2 ≤
    ((∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ^ 2 ∂D.π) -
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π) ^ 2) *
    ((∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ^ 2 ∂D.π) -
      (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) ^ 2) := by
  exact integral_cumulativeCellObservable_rawCovariance_sq_le
    D (actualOddFiniteField D E hradius) Ncut σ U θ
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x y
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π)
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π)
    rfl rfl

/-- Symmetry for the same literal native coarse responses at their actual
means, with both anchors retained. -/
theorem native_actualCoarse_centeredAtMean_mul_comm
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x y : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π) *
      (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) ∂D.π) =
    ∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) y ω ∂D.π) *
      (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω -
      ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x ω ∂D.π) ∂D.π := by
  exact integral_cumulativeCellObservable_centered_mul_comm
    D (actualOddFiniteField D E hradius) Ncut σ U θ
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x y _ _

end
end SquareIce.ComponentBandBridge.O3ActualCellCovariancePairClient
