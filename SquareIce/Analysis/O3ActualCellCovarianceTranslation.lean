/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentTranslation

/-!
# Canonical covariance transport for actual cells

An even translation shifts both the cell anchors and the grid offset.  This
module strengthens the accepted arbitrary-center product transport in two
ways: the uncentered two-anchor moment transports, and the center at each
translated anchor is its own literal first moment.  Thus canonical covariance
is transported without an equal-mean premise.  The equalities are signed; in
particular, no nonnegativity of covariance is asserted.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellMixingAverage O3ActualCellSecondMomentNear
open O3ActualCellSecondMomentTranslation
open SquareIce.CellAveraging
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

noncomputable section

/-- The raw two-anchor cross-moment transports under one common even
translation.  Both anchors and the grid offset change literally; no
integrability or first-moment hypothesis is needed. -/
theorem integral_cumulativeCellObservable_mul_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x y : Lattice) :
    (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) =
      ∫ ω, cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω *
        cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (y - z) ω ∂D.π := by
  simpa only [sub_zero] using
    integral_cumulativeCellObservable_centered_mul_translate_of_even
      D hfinite Ncut σ U θ F z hz x y 0 0

/-- Canonical centered covariance transports under an arbitrary even
translation.  On the right, each center is definitionally the first moment of
the observable at that translated anchor and shifted offset. -/
theorem integral_cumulativeCellObservable_canonicalCovariance_translate_of_even
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x y : Lattice) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) ∂D.π) =
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (x - z) ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (x - z) ω ∂D.π) *
      (cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (y - z) ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (y - z) ω ∂D.π) ∂D.π := by
  rw [← integral_cumulativeCellObservable_translate_of_even
      D hfinite Ncut σ U θ F z hz x,
    ← integral_cumulativeCellObservable_translate_of_even
      D hfinite Ncut σ U θ F z hz y]
  exact integral_cumulativeCellObservable_centered_mul_translate_of_even
    D hfinite Ncut σ U θ F z hz x y _ _

/-- Canonical covariance at the original anchors equals the translated raw
cross-moment minus the product of the two translated canonical means.  This
is the exact raw-moment normalization; negative covariance is retained. -/
theorem integral_cumulativeCellObservable_canonicalCovariance_eq_translated_raw_sub_mean_mul
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (z : Lattice) (hz : EvenFace z)
    (x y : Lattice) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) ∂D.π) =
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω *
        cumulativeCellObservable D hfinite Ncut σ U
          (θ - offsetCast U z) F (y - z) ω ∂D.π) -
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (x - z) ω ∂D.π) *
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U
        (θ - offsetCast U z) F (y - z) ω ∂D.π) := by
  rw [integral_cumulativeCellObservable_canonicalCovariance_translate_of_even
    D hfinite Ncut σ U θ F z hz x y]
  exact integral_cumulativeCellObservable_centered_mul
    D hfinite Ncut σ U (θ - offsetCast U z) F (x - z) (y - z) _ _ rfl rfl

end
end SquareIce.ComponentBandBridge.O3ActualCellCovarianceTranslation
