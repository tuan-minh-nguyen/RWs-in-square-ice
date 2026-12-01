/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2ActualBracketMaximal

/-!
# Literal tiled-current clients of the qfb maximal bracket bounds

Both the outgoing and adjoint completed-arrival processes are instantiated at
the unchanged tiled arrow-weighted origin current.  Their finite bounds are
proved by the accepted fixed-bond current estimate, so no boundedness premise
occurs in either client statement.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.Analysis.O2ActualBracketMaximalClient

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal

/-- Literal tiled forward completed-arrival maximum, with the explicit Doob
coefficient four and the unchanged cumulative forward bracket. -/
theorem integral_sq_partialSups_tiledForward_le_four_bracket
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (partialSups (fun k z => ‖qfbRawCompletedProcess
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start k z‖) N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      4 * ∫ z, qfbCumulativeBracket
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start N z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact integral_sq_partialSups_qfbRawCompletedProcess_le_four_bracket _ hB a start N

/-- Literal tiled backward completed-arrival maximum on the actual adjoint
law, again with coefficient four and the backward bracket density sum. -/
theorem integral_sq_partialSups_tiledBackward_le_four_bracket
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (partialSups (fun k z => ‖qfbBackwardRawProcess U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start k z‖) N z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
      4 * ∫ z, qfbBackwardCumulativeBracket U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a start N z
        ∂qfbAdjointClockSkeletonLaw U a start := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  have hBabs : ∀ i b, |tiledArrowWeightedOriginCurrent G U ν hν P i b| ≤ B := by
    intro i b
    simpa only [Real.norm_eq_abs] using hB i b
  exact integral_sq_partialSups_qfbBackwardRawProcess_le_four_bracket U _
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hBabs a start N

end

end SquareIce.Analysis.O2ActualBracketMaximalClient
