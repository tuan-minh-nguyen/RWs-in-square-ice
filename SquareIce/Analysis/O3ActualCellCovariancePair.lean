/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentBase

/-!
# Pairwise covariance bounds for actual cumulative cells

The accepted finite-range construction makes every centered pair product
integrable.  This file exposes the resulting pairwise Cauchy--Schwarz estimate,
rather than weakening it to the total second-moment budget.  It also records
symmetry and the raw-moment normalization at the two actual cell means.

No equality of the two means, independence, covariance decay, or vanishing mean
is assumed.  Negative covariance is handled by the squared/absolute estimates.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCovariancePair

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentBase

noncomputable section

/-- Centered pair integration is symmetric at arbitrary deterministic centers. -/
theorem integral_cumulativeCellObservable_centered_mul_comm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) =
    ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ∂D.π := by
  apply integral_congr_ae
  exact ae_of_all _ fun ω => mul_comm _ _

/-- The absolute centered pair integral is bounded by the product of the two
centered standard deviations.  The centers need not be means. -/
theorem abs_integral_cumulativeCellObservable_centered_mul_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ) :
    |∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π| ≤
    Real.sqrt (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ^ 2
        ∂D.π) *
      Real.sqrt (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ^ 2
        ∂D.π) := by
  have hx : Integrable (fun ω =>
      (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ^ 2) D.π := by
    simpa only [pow_two] using integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F x x mx mx
  have hy : Integrable (fun ω =>
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ^ 2) D.π := by
    simpa only [pow_two] using integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F y y my my
  apply InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    hx hy (ae_of_all _ fun ω => sq_nonneg _) (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [] with ω
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]

/-- Pairwise Cauchy--Schwarz in squared form.  Squaring retains negative
covariance instead of replacing it by zero or by a one-sided bound. -/
theorem integral_cumulativeCellObservable_centered_mul_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) ^ 2 ≤
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ^ 2 ∂D.π) *
      ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ^ 2 ∂D.π := by
  have hx0 : 0 ≤ ∫ ω,
      (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg _
  have hy0 : 0 ≤ ∫ ω,
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg _
  have hcs := abs_integral_cumulativeCellObservable_centered_mul_le
    D hfinite Ncut σ U θ F x y mx my
  have hsq := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hcs
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hy0] using hsq

/-- At the actual means of the two anchors, the raw cross-moment normalization
satisfies the exact covariance inequality `Cov² ≤ VarX * VarY`. -/
theorem integral_cumulativeCellObservable_rawCovariance_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ)
    (hmx : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) = mx)
    (hmy : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) = my) :
    ((∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) - mx * my) ^ 2 ≤
    ((∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ^ 2 ∂D.π) - mx ^ 2) *
      ((∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ^ 2 ∂D.π) - my ^ 2) := by
  rw [← integral_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F x y mx my hmx hmy,
    ← integral_cumulativeCellObservable_centered_sq_eq_variance
      D hfinite Ncut σ U θ F x mx hmx,
    ← integral_cumulativeCellObservable_centered_sq_eq_variance
      D hfinite Ncut σ U θ F y my hmy]
  exact integral_cumulativeCellObservable_centered_mul_sq_le
    D hfinite Ncut σ U θ F x y mx my

end
end SquareIce.ComponentBandBridge.O3ActualCellCovariancePair
