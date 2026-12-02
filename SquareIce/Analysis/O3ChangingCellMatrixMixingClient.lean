/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMatrixMixing

/-! Native checks for matrix polarization of normalized actual-cell mixing. -/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixingClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- On a concrete 4-by-4 native grid, the quadratic form of the averaged
matrix at the first physical datum-basis vector has exactly weight `1/16`.
No scalar replacement of the matrix is made in the main theorem. -/
example (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ω : Environment) :
    inner ℝ (datum2Basis (Sum.inl 0))
      (normalizedCellCoarse_periodicGridAverage D hfinite Ncut σ U θ (N := 4)
        x₀ ν hν t ω (datum2Basis (Sum.inl 0))) =
      (1 / 16 : ℝ) * ∑ q : Fin 4 × Fin 4,
        cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t (datum2Basis (Sum.inl 0)))
          (cumulativeCellPeriodicGrid U (N := 4) x₀ q) ω := by
  have h := normalizedCellCoarse_periodicGridAverage_quadratic
    D hfinite Ncut σ U θ (N := 4) x₀ ν hν t (datum2Basis (Sum.inl 0)) ω
  norm_num at h ⊢
  exact h

/-- The averaged matrix is symmetric before any basis is chosen; this is the
native symmetry premise consumed by the finite matrix polarization. -/
example (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ω : Environment) :
    ((normalizedCellCoarse_periodicGridAverage D hfinite Ncut σ U θ (N := N)
      x₀ ν hν t ω : Datum2 →L[ℝ] Datum2) :
        Datum2 →ₗ[ℝ] Datum2).IsSymmetric := by
  apply LinearMap.IsSymmetric.smul (star_trivial _)
  rw [ContinuousLinearMap.toLinearMap_sum]
  apply LinearMap.isSymmetric_sum
  intro q _hq
  exact O3ChangingCellOuterMoment.normalizedCellCoarse_isSymmetric U _ ν hν t

end
end SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixingClient
