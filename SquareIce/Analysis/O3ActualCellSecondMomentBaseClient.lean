/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentBase
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
Literal native client for the base centered second moment.

The center is definitionally the actual first moment of the fixed-phase,
fixed-offset coarse response.  Thus this client has no separate mean theorem,
stationarity-in-law, equal-energy or statistical-centering hypothesis.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBaseClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentBase

noncomputable section

/-- The literal `actualOddFiniteField`/`cellCoarse` client at its canonical
mean.  Its coefficient is exactly `18 + 128*C*L^2` for the accepted fourth
normalized-height moment constant `C`. -/
theorem native_actualCoarse_centeredAtMean_explicit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) x₀ ω -
        ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
            (by linarith) P)) x₀ ω ∂D.π) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 := by
  exact exists_nativeActualCoarse_centeredSecondMoment_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π)
    ν s hν hνs P hscale hp hq rfl

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBaseClient
