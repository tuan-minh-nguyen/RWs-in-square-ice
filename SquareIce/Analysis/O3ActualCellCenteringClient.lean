import SquareIce.Analysis.O3ActualCellCentering
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-! Literal clients for the actual cumulative-cell product and centering results. -/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellCenteringClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open O3ActualCellCentering
open CellGrid FiniteCell FiniteCell.Grid

noncomputable section

variable (D : StationaryModel)
variable (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
variable (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
variable (F : (Rect.Face U → ℝ) → ℝ)

example (x : Lattice) (ω : Environment) :
    cumulativeCellObservable D hfinite Ncut σ U θ F x ω =
      F (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        U ((ω, σ), θ) x) := rfl

example (x y : Lattice) :
    Integrable (fun ω =>
      cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω) D.π :=
  integrable_cumulativeCellObservable_mul D hfinite Ncut σ U θ F x y

example (x y : Lattice) (mx my : ℝ) :
    Integrable (fun ω =>
      (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my)) D.π :=
  integrable_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ F x y mx my

example (x y : Lattice) (mx my : ℝ)
    (hmx : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω ∂D.π) = mx)
    (hmy : (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) = my) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x ω - mx) *
      (cumulativeCellObservable D hfinite Ncut σ U θ F y ω - my) ∂D.π) =
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x ω *
        cumulativeCellObservable D hfinite Ncut σ U θ F y ω ∂D.π) - mx * my :=
  integral_cumulativeCellObservable_centered_mul
    D hfinite Ncut σ U θ F x y mx my hmx hmy

example {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice) (m : ℝ) :
    (∫ ω, ((((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N, cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω) - m) ^ 2 ∂D.π) =
      (((N : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m) *
            (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m) ∂D.π :=
  integral_cumulativeCellObservable_centered_gridAverage_sq
    D hfinite Ncut σ U θ hN c F m

/-- The native common-law finite-component witness and the literal coarse
quadratic response, at two unrestricted cell anchors. -/
theorem native_actualCoarse_centered_integrable
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (x y : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (mx my : ℝ) :
    Integrable (fun ω =>
      ((fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (augmentedCellFaceData
            (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
            U ((ω, σ), θ) x) - mx) *
        ((fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
          (augmentedCellFaceData
            (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
            U ((ω, σ), θ) y) - my)) D.π := by
  exact integrable_cumulativeCellObservable_centered_mul
    D (actualOddFiniteField D E hradius) Ncut σ U θ
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)) x y mx my

end
end SquareIce.ComponentBandBridge.O3ActualCellCenteringClient
