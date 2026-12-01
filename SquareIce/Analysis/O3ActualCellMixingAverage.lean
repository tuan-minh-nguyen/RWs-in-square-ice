import SquareIce.Analysis.O3ActualCellCentering
import SquareIce.Analysis.O3CellMixingAverage
import SquareIce.Components.O3LocalDependence

/-!
# Near/far covariance summation for the actual cumulative cell

This file specializes the generic square-grid covariance estimate to the
literal fixed-phase, fixed-offset cumulative cell observable.  Centering is
allowed to vary from cell to cell.  Pairwise integrability is discharged by
finite range; the near and far bounds on signed centered covariance integrals
remain explicit hypotheses.  No independence or covariance decay is proved.

The final theorem transports the accepted finite-arrow determination theorem
to the same scalar observable.  It is a deterministic locality statement and
does not supply either of the statistical covariance hypotheses.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellMixingAverage

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3LocalDependence
open SquareIce.CellAveraging

noncomputable section

/-- Exact centered second-moment expansion for the actual cumulative cell,
with an arbitrary deterministic center at every grid point.  The factor before
the double sum is exactly `N⁻⁴`; all signed covariance terms are retained. -/
theorem integral_cumulativeCellObservable_centered_gridAverage_sq_eq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) =
      (((N : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
            (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π := by
  let X : Fin N × Fin N → Environment → ℝ := fun q ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q
  have hprod : ∀ q q', Integrable (fun ω => X q ω * X q' ω) D.π := by
    intro q q'
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F (c q) (c q') (m q) (m q')
  exact integral_gridAverage_sq_eq D.π X hprod

/-- Actual-cell near/far covariance summation.  The only statistical inputs
are upper bounds for the signed integrals of the centered products appearing
in the exact expansion.  In particular, no product law between cells and no
conditional independence is assumed. -/
theorem integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ)
    (d : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ q q', q' ∈ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ A)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) ≤
      A * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := by
  let X : Fin N × Fin N → Environment → ℝ := fun q ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q
  have hprod : ∀ q q', Integrable (fun ω => X q ω * X q' ω) D.π := by
    intro q q'
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F (c q) (c q') (m q) (m q')
  exact integral_gridAverage_sq_le_of_covariance
    D.π hN X hprod d hA hB hnear hfar

/-- The accepted finite-arrow cell determination interface applies to every
scalar observable of the same augmented cumulative cell.  The observation
box is centered at a point at distance at most one from the cell anchor.
This proves locality only; it does not turn distant cells into independent
random variables or discharge `hnear`/`hfar` above. -/
theorem exists_cumulativeCellObservable_arrowBox
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ ω η : Environment,
        BoxArrowAgreement (max U.m U.n + 1 + 2 ^ Ncut + 1)
          (translate z ω) (translate z η) →
        cumulativeCellObservable D hfinite Ncut σ U θ F x ω =
          cumulativeCellObservable D hfinite Ncut σ U θ F x η := by
  obtain ⟨z, hz₁, hz₂, hdata⟩ :=
    exists_cumulativeCellData_arrowBox D hfinite Ncut σ U θ x
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro ω η h
  have hfaces := congrArg F (hdata ω η h)
  simpa only [cumulativeCellObservable, augmentedCellFaceData,
    cumulativeAugmentedFaceField, cumulativeNormalizedPhaseObservable,
    fixedPhaseObservable] using hfaces

/-- Finite-arrow determination for the exact centered products consumed by the
near/far covariance hypotheses.  Each factor may use its own accepted cell
observation box and its own deterministic centering value.  Equality of these
products under agreement is not an independence or product-law assertion. -/
theorem exists_cumulativeCellObservable_centered_mul_arrowBox
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x y : Lattice) (mx my : ℝ) :
    ∃ zx zy : Lattice,
      (|(cellAnchor U θ x - zx).1| ≤ 1 ∧ |(cellAnchor U θ x - zx).2| ≤ 1) ∧
      (|(cellAnchor U θ y - zy).1| ≤ 1 ∧ |(cellAnchor U θ y - zy).2| ≤ 1) ∧
      ∀ ω η : Environment,
        BoxArrowAgreement (max U.m U.n + 1 + 2 ^ Ncut + 1)
          (translate zx ω) (translate zx η) →
        BoxArrowAgreement (max U.m U.n + 1 + 2 ^ Ncut + 1)
          (translate zy ω) (translate zy η) →
        (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
          (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) =
        (cumulativeCellObservable D hfinite Ncut σ U θ F x η - mx) *
          (cumulativeCellObservable D hfinite Ncut σ U θ F y η - my) := by
  obtain ⟨zx, hzx₁, hzx₂, hx⟩ :=
    exists_cumulativeCellObservable_arrowBox D hfinite Ncut σ U θ F x
  obtain ⟨zy, hzy₁, hzy₂, hy⟩ :=
    exists_cumulativeCellObservable_arrowBox D hfinite Ncut σ U θ F y
  refine ⟨zx, zy, ⟨hzx₁, hzx₂⟩, ⟨hzy₁, hzy₂⟩, ?_⟩
  intro ω η hboxx hboxy
  rw [hx ω η hboxx, hy ω η hboxy]

end
end SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
