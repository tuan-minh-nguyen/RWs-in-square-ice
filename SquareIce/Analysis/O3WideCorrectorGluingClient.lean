/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorGluing

set_option autoImplicit false
set_option warningAsError true

/-!
# Native downstream client of global weighted corrector gluing

The constant macroscopic pair gives a direct cutoff-`0`-to-`1` consumer of
`cumulativeNormalized_cellCoarse_le_two_tile_old_add_two_defect`.  This is a
non-vacuous native client, not a proof of the old-cell average, insertion
moment, boundary comparison, `celwide.variance`, or `celwide`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Client

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open CellGrid.Rect
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Direct native cutoff-`0`-to-`1` consumer with constant macroscopic fields.
The two global admissibility premises are proved by simplification. -/
theorem cutoffOne_constantMacro_tiled_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice) (ω : Environment)
    (P : (Fin N × Fin N) → Datum2) (Pglobal : Datum2) (ν : ℝ) (hν : 0 < ν) :
    let F := datumConstant (largeSquare N r hN hr) (WithLp.fst Pglobal)
    let J := datumConstant (largeSquare N r hN hr) (WithLp.snd Pglobal)
    inner ℝ Pglobal (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite 1 σ)
        (largeSquare N r hN hr) ν hν θ x ω Pglobal) ≤
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (P q) (CelisoDuality.cellCoarse (smallSquare r hr)
          (restrictTileFace N r hN hr q (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 0 σ y ω)))
          ν hν (P q))) +
      2 * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        insertionDefectEnergy (smallSquare r hr) ν hν
          (restrictTileFace N r hN hr q (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 0 σ y ω)))
          (restrictTileFace N r hN hr q
            (cumulativeIntervalFaceData D hfinite 0 1 σ (largeSquare N r hN hr) θ x ω))
          (P q) (restrictTileEdge N r hN hr q F) (restrictTileEdge N r hN hr q J)) := by
  dsimp only
  exact cumulativeNormalized_cellCoarse_le_two_tile_old_add_two_defect
    D hfinite (Nat.zero_le 1) σ N r hN hr θ x ω P Pglobal _ _ ν hν
    (by simp [macroPrimalDefect]) (by simp [macroDualDefect])

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Client
