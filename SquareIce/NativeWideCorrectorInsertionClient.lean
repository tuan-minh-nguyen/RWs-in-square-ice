/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.NativeWideCorrectorInsertion

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual cumulative-law consumer of native wide corrector insertion

The constant macroscopic datum makes the two admissibility checks definitional.
The old/new streams are nevertheless the genuine cumulative one-copy fields
on the same environment, phase, cell offset and lattice anchor.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.Client

open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion

noncomputable section

/-- Direct cutoff-`0`-to-`1` consumer on the actual augmented environment.
Only the cell data and positive rate are arguments; no covariance, recursion,
`celiso`, protective-event or spectral premise is supplied. -/
theorem cutoffOne_constantMacro_insertion_consumer
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    let g := cellFaceData U θ x
      (fun y => cumulativeNormalizedPhaseObservable D hfinite 0 σ y ω)
    let ψ := cumulativeIntervalFaceData D hfinite 0 1 σ U θ x ω
    inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite 1 σ)
        U ν hν θ x ω P) ≤
      streamEnergy ν (Rect.streamOperator U (fun f => g f + ψ f))
        (FiniteCell.pair (insertedPrimal U ν hν g P
          (datumConstant U (WithLp.fst P)))
          (insertedDual U ν hν g ψ P
            (datumConstant U (WithLp.snd P)))) := by
  dsimp only
  exact cumulativeNormalized_observableCoarse_le_insertedCompetitorEnergy
    D hfinite (Nat.zero_le 1) σ U θ x ω ν hν P
    (datumConstant U (WithLp.fst P)) (datumConstant U (WithLp.snd P))
    (by simp [macroPrimalDefect]) (by simp [macroDualDefect])

end

end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.Client
