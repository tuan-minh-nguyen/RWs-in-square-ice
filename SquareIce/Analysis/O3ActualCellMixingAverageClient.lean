import SquareIce.Analysis.O3ActualCellMixingAverage
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-! Literal clients for actual-cell covariance summation and locality. -/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellMixingAverageClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3LocalDependence O3ActualCellMixingAverage
open SquareIce.CellAveraging

noncomputable section

variable (D : StationaryModel)
variable (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
variable (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
variable (F : (Rect.Face U → ℝ) → ℝ)

example {N : ℕ} (c : Fin N × Fin N → Lattice) (m : Fin N × Fin N → ℝ) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) =
      (((N : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
            (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π :=
  integral_cumulativeCellObservable_centered_gridAverage_sq_eq
    D hfinite Ncut σ U θ c F m

example {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (m : Fin N × Fin N → ℝ) (d : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ q q', q' ∈ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ A)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) ≤
      A * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B :=
  integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    D hfinite Ncut σ U θ hN c F m d hA hB hnear hfar

example (x : Lattice) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ ω η : Environment,
        BoxArrowAgreement (max U.m U.n + 1 + 2 ^ Ncut + 1)
          (translate z ω) (translate z η) →
        cumulativeCellObservable D hfinite Ncut σ U θ F x ω =
          cumulativeCellObservable D hfinite Ncut σ U θ F x η :=
  exists_cumulativeCellObservable_arrowBox D hfinite Ncut σ U θ F x

example (x y : Lattice) (mx my : ℝ) :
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
          (cumulativeCellObservable D hfinite Ncut σ U θ F y η - my) :=
  exists_cumulativeCellObservable_centered_mul_arrowBox
    D hfinite Ncut σ U θ F x y mx my

/-- The native actual finite-component witness and the literal coarse
quadratic cell response.  The signed near/far centered-covariance bounds are
retained verbatim as premises; the finite-range argument supplies only the
integrability needed by the summation. -/
theorem native_actualCoarse_centered_gridAverage_sq_le_of_covariance
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (m : Fin N × Fin N → ℝ) (d : ℕ) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ q q', q' ∈ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (c q) ω - m q) *
        (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (c q') ω - m q') ∂D.π) ≤ A)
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
      A * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := by
  exact integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN c
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
    m d hA hB hnear hfar

end
end SquareIce.ComponentBandBridge.O3ActualCellMixingAverageClient
