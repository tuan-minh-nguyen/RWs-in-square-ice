/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideMacroBoundaryComparison

set_option autoImplicit false
set_option warningAsError true

/-!
# Native clients of the exact macro/tile boundary comparison

The deterministic client uses the actual cumulative cutoff-`1` face data.
The expectation client integrates the exact energy identity, so its only
bounded statistical input is the expectation of the complete weighted
boundary defect. No pointwise smallness or generic replacement energy is
introduced. Integrability of the global energy and boundary defect remains an
explicit input; no changing-cell moment theorem is claimed here.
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

noncomputable section

/-- Literal deterministic cutoff-`1` consumer, ending in the actual normalized
logarithmic energy budget. -/
theorem cutoffOne_constantMacro_boundary_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice) (ω : Environment)
    (F J : EdgeField (largeSquare N r hN hr)) {c s L ν : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hB : tileStreamBoundaryDefect N r hN hr
      (cellFaceData (largeSquare N r hN hr) θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)) F ≤
      L * s ^ 4 / (r : ℝ)) :
    let g := cellFaceData (largeSquare N r hN hr) θ x
      (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)
    (∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q g))
        (FiniteCell.pair (restrictTileEdge N r hN hr q F)
          (restrictTileEdge N r hN hr q J))) ≤
      streamEnergy s (streamOperator (largeSquare N r hN hr) g)
        (FiniteCell.pair F J) +
      (2 * L) * (Real.log s / (ν * s)) := by
  dsimp only
  exact sum_tile_streamEnergy_le_global_add_log N r hN hr _ F J
    hc hL hν hνs hs3 hsc hwide hB

/-- Exact expectation transport for the actual cutoff-`1` cumulative field.
The global energy and defect integrability assumptions are exactly what is
needed to apply integral additivity; local integrability is not assumed. -/
theorem cutoffOne_macro_boundary_expectation_exact_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (F J : Environment → EdgeField (largeSquare N r hN hr)) (s : ℝ)
    (hglobal : Integrable (fun ω =>
      streamEnergy s (streamOperator (largeSquare N r hN hr)
        (cellFaceData (largeSquare N r hN hr) θ x
          (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)))
        (FiniteCell.pair (F ω) (J ω))) D.π)
    (hdef : Integrable (fun ω => tileStreamBoundaryDefect N r hN hr
      (cellFaceData (largeSquare N r hN hr) θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))
      (F ω)) D.π) :
    (∫ ω, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q
          (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))))
        (FiniteCell.pair (restrictTileEdge N r hN hr q (F ω))
          (restrictTileEdge N r hN hr q (J ω))) ∂D.π) =
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr)
        (cellFaceData (largeSquare N r hN hr) θ x
          (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)))
        (FiniteCell.pair (F ω) (J ω)) ∂D.π) +
      s⁻¹ * (∫ ω, tileStreamBoundaryDefect N r hN hr
        (cellFaceData (largeSquare N r hN hr) θ x
          (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))
        (F ω) ∂D.π) := by
  calc
    _ = ∫ ω, (streamEnergy s (streamOperator (largeSquare N r hN hr)
          (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)))
          (FiniteCell.pair (F ω) (J ω)) +
        s⁻¹ * tileStreamBoundaryDefect N r hN hr
          (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))
          (F ω)) ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact sum_tile_streamEnergy_eq_global_add_boundary N r hN hr _ (F ω) (J ω) s
    _ = _ := by
      rw [integral_add hglobal (hdef.const_mul s⁻¹), integral_const_mul]

/-- Expected macro/tile comparison and actual logarithmic energy absorption on
the native cutoff-`1` field. The boundary input is exactly the expectation of
`tileStreamBoundaryDefect`, including every tile mass and every tile edge. -/
theorem cutoffOne_macro_boundary_expectation_log_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (F J : Environment → EdgeField (largeSquare N r hN hr)) {c s L ν : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hglobal : Integrable (fun ω =>
      streamEnergy s (streamOperator (largeSquare N r hN hr)
        (cellFaceData (largeSquare N r hN hr) θ x
          (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)))
        (FiniteCell.pair (F ω) (J ω))) D.π)
    (hdef : Integrable (fun ω => tileStreamBoundaryDefect N r hN hr
      (cellFaceData (largeSquare N r hN hr) θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))
      (F ω)) D.π)
    (hB : (∫ ω, tileStreamBoundaryDefect N r hN hr
      (cellFaceData (largeSquare N r hN hr) θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))
      (F ω) ∂D.π) ≤ L * s ^ 4 / (r : ℝ)) :
    (∫ ω, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q
          (cellFaceData (largeSquare N r hN hr) θ x
            (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω))))
        (FiniteCell.pair (restrictTileEdge N r hN hr q (F ω))
          (restrictTileEdge N r hN hr q (J ω))) ∂D.π) ≤
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr)
        (cellFaceData (largeSquare N r hN hr) θ x
          (fun y => cumulativeNormalizedPhaseObservable D hfinite 1 σ y ω)))
        (FiniteCell.pair (F ω) (J ω)) ∂D.π) +
      (2 * L) * (Real.log s / (ν * s)) := by
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [cutoffOne_macro_boundary_expectation_exact_client D hfinite σ N r hN hr
    θ x F J s hglobal hdef]
  exact add_le_add (le_refl _)
    (add_scaled_boundary_le_log hc hL hrR hν hνs hs3 hsc hwide hB)

end
end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Client
