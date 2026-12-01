/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentFarCS
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Literal canonical-mean client for the unconditional far input

The common deterministic center is definitionally the actual first moment at
the base cell. No separate mean identification, far-covariance hypothesis, or
nonnegativity premise for a chosen far budget is needed. The additional far
term on the right is the explicit base second-moment bound, not a decay rate.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCSClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentBase O3ActualCellSecondMomentTranslation
open O3ActualCellSecondMomentFarCS
open SquareIce.CellAveraging

noncomputable section

/-- Literal native period-grid client at the canonical base mean. Its final
`+ (18 + 128*C*L²)*s²` is the unconditional far Young contribution. -/
theorem native_actualCoarse_centeredAtMean_periodicGridAverage_explicit_bound_no_far
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (d : ℕ)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
              (by linarith) P)) (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            ∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
              Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
                (by linarith) P)) x₀ ω ∂D.π)) ^ 2 ∂D.π) ≤
        ((18 + 128 * C * L ^ 2) * s ^ 2) * (2 * (d : ℝ) + 1) ^ 2 +
          (18 + 128 * C * L ^ 2) * s ^ 2 := by
  exact exists_nativeActualCoarse_centered_periodicGridAverage_explicit_bound_no_far
    D E hradius hcross S L hL Ncut σ U θ hN x₀
    (∫ ω, cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω ∂D.π)
    d ν s hν hνs P hscale hp hq rfl

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCSClient
