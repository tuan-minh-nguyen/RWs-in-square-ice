/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.ConstantStreamCoarseResponse
import SquareIce.Analysis.FocalSlitCoarseMatrixArithmetic
import SquareIce.Analysis.CellJoinedGraph

/-!
# A legitimate nonzero-stream rectangular client

This client uses the existing nondegenerate `2 × 2` weighted rectangle, the
constant stream height `1/2`, and mass `1`.  The complete coarse matrix and
one actual corrector-flux/source response are computed.  A second evaluation
at the right focal mass records the obstruction to reusing the zero-stream
mixed-block table.
-/

namespace SquareIce.FiniteCell.ConstantStreamResponse.Client

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.FiniteCell.CellIsotropy
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.ConstantStreamResponse

/-- The client is a genuine nonzero signed stream operator, not just a
hand-entered matrix with nonzero coefficients. -/
theorem rect22_halfstream_ne_zero :
    Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)) ≠ 0 := by
  exact streamOperator_const_ne_zero rect22 (by norm_num)

/-- The full physical coarse matrix at mass one.  Rows and columns are
`(p₀,p₁,q₀,q₁)` in the canonical `datum2Basis` reindexed by `finSumFinEquiv`. -/
theorem rect22_unitmass_halfstream_matrix :
    coarseMatrix4 1 one_pos (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
      (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22) =
    ![![2, 0, 0, -1],
      ![0, 2, 1, 0],
      ![0, 1, 1, 0],
      ![-1, 0, 0, 1]] := by
  rw [grid_coarseMatrix4_constantStream]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [constantStreamMatrix]

/-- Exact actual corrector-flux response to the unit potential-source datum
`P=(e₀,0)`.  The old zero-stream value would be `-e₀`; the retained pp block
changes it to `-2e₀`. -/
theorem rect22_unitmass_halfstream_celflux :
    datumMean rect22
      (correctorFlux 1 (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
        (primalMinimizer 1 one_pos
          (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
          (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22)
          (datum2Basis (Sum.inl 0)))) =
      -(2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [grid_celflux_constantStream]
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;>
    norm_num [response, responseData, datumOf, pairOf, planeOf, vectorOf,
      datum2Basis_inl]

/-- At the right focal mass the mixed potential/flux entry is `-3/11`, not
zero.  This is an entrywise obstruction to zero-stream focal identity
transport; it is not a claim of isotropy or of small physical response. -/
theorem rect22_focalRight_halfstream_mixed :
    (11 / 3 : ℝ) ∈ SquareIce.Analysis.JoukowskiTwoConstants.focalSlit
      (8 / 3 : ℝ) (1 / 2 : ℝ) ∧
    coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
      (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inr 1) = -3 / 11 := by
  constructor
  · norm_num [SquareIce.Analysis.JoukowskiTwoConstants.focalSlit]
  · rw [grid_coarseMatrix_constantStream_pq_01]
    norm_num

end

end SquareIce.FiniteCell.ConstantStreamResponse.Client
