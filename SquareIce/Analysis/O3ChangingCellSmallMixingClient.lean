/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellSmallMixing

/-! Native checks for scale-small actual-cell mixing. -/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellSmallMixingClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCS
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- The first physical datum-basis vector really has the normalized-error
quadratic identity used by the mixing theorem. -/
example (U : Rect) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (g : Face U → ℝ) :
    normalizedUnitCellQuadratic U ν hν t (datum2Basis (Sum.inl 0)) g =
      inner ℝ (datum2Basis (Sum.inl 0)) ((normalizedCellCoarse U g ν hν t -
        ContinuousLinearMap.id ℝ Datum2) (datum2Basis (Sum.inl 0))) + 1 := by
  exact normalizedUnitCellQuadratic_eq_error_add_one U ν hν t
    (datum2Basis.norm_eq_one (Sum.inl 0)) g

/-- On a concrete 4-by-4 native periodic grid with near radius one, the new
near coefficient is exactly `9/16`.  The signed far-covariance premise is kept. -/
example (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ) (m₀ B : ℝ) (hB : 0 ≤ B)
    (hfar : ∀ q q' : Fin 4 × Fin 4, q' ∉ nearbyCells q 1 →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := 4) x₀ q) ω - m₀) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := 4) x₀ q') ω - m₀)
        ∂D.π) ≤ B) :
    (∫ ω, (((4 : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin 4 × Fin 4,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := 4) x₀ q) ω - m₀)) ^ 2
        ∂D.π) ≤
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π) * (9 / 16 : ℝ) + B := by
  have h := integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance_sharp
    (N := 4) D (actualOddFiniteField D E hradius) Ncut σ U θ (by decide)
    x₀ F m₀ 1 hB hfar
  norm_num at h ⊢
  exact h

end
end SquareIce.ComponentBandBridge.O3ChangingCellSmallMixingClient
