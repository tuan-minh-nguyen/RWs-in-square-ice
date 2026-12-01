import SquareIce.Analysis.O3ActualCellSecondMomentNear
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-! Literal native client retaining only the far actual-cell covariance input. -/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNearClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open SquareIce.CellAveraging

noncomputable section

variable (D : StationaryModel)
variable (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)

/-- For the native actual finite-component witness and the literal coarse
quadratic cell response, the near contribution is the explicit sum of
individual centered second moments.  Only the genuine far signed-covariance
bound is retained. -/
theorem native_actualCoarse_centered_gridAverage_sq_le_of_far_covariance
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (m : Fin N × Fin N → ℝ) (d : ℕ) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (c q) ω - m q) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (c q') ω - m q') ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
            (c q) ω - m q)) ^ 2 ∂D.π) ≤
      cumulativeCellObservable_centeredSecondMomentBudget
          D (actualOddFiniteField D E hradius) Ncut σ U θ c
          (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) m *
        ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := by
  exact integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN c
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
    m d hB hfar

/-- The explicit budget collapses to zero on the empty grid. -/
example
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (c : Fin 0 × Fin 0 → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin 0 × Fin 0 → ℝ) :
    cumulativeCellObservable_centeredSecondMomentBudget
      D hfinite Ncut σ U θ c F m = 0 := by
  simp [cumulativeCellObservable_centeredSecondMomentBudget]

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNearClient
