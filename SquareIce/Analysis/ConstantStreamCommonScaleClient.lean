/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.ConstantStreamCommonScale
import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Analysis.CellJoinedGraph

/-!
# A nonzero constant-stream common-scale client

The native two-by-two cell and the actual sixteen-environment stationary orbit
are used at stream height `1/2`, axis zero, unit scale and mass `1/4`.  The
full axis response is `(2,1,1,-1)`, while the actual tiled corrector statistics
are zero.  The resulting explicit response cap retains the omitted forcing.
No changing-cell or small-mass conclusion is claimed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike
open Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream.Client

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CellGrid.Rect
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.FiniteCell.CellIsotropy

noncomputable section

/-- The signed stream on the client's actual cell is genuinely nonzero. -/
theorem rect22_halfstream_cellOperator_ne_zero (a : Environment × GridOffset rect22) :
    Rect.streamOperator rect22
      (fieldCellFaceData (constantFaceField (1 / 2 : ℝ)) rect22 a 0) ≠ 0 := by
  rw [constantFaceField_cellData]
  exact streamOperator_const_ne_zero rect22 (by norm_num)

/-- Exact full response on the common axis datum.  Coordinates are potential
first, then flux; all pp/pq/qp/qq terms are computed, not just the quadratic. -/
theorem rect22_halfstream_axis0_response :
    coarseOperator 1 one_pos (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
      (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22)
      (axisDatum 0 1) = pairOf ((2, 1), (1, -1)) := by
  rw [grid_coarseOperator_constantStream]
  unfold response
  congr 1
  norm_num [responseData, datumOf, axisDatum, axisVector, Rect.unitVector,
    pairOf, planeOf]

/-- The same nonzero cell has exactly zero actual Dirichlet statistic on the
sixteen-environment stationary orbit. -/
theorem finiteOrbit_halfstream_axis0_dirichlet :
    axisDirichletEnergy FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) rect22 0 1 = 0 := by
  exact axisDirichletEnergy_constantFaceField FiniteOrbitExample.model rect22 0 1 (1 / 2)

/-- The original strict positive-primal premise is impossible on this genuine
nonzero-stream example. -/
theorem finiteOrbit_halfstream_axis0_primal_not_pos :
    ¬ 0 < axisCommonScalePrimalBudget FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) rect22 0 1 := by
  exact not_pos_axisCommonScalePrimalBudget_constantFaceField
    FiniteOrbitExample.model rect22 0 1 (1 / 2)

/-- Common-scale relation for the native `2 × 2` cell: `lambda=1/4`. -/
theorem rect22_quarterMass_commonScale :
    (1 / 4 : ℝ) * (rect22.m : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1 := by
  norm_num [rect22]

/-- The complete residual budget at the actual example is `16+16*N^2`.
The strong omitted-stream coefficient vanishes by the proved zero trial;
`N` is still the literal separate omitted-forcing norm. -/
theorem finiteOrbit_halfstream_axis0_residualBudget :
    axisCommonScaleResidualBudget FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ)) rect22 0 1 (8 * (1 / 2 : ℝ) ^ 2) (1 / 4) =
    16 + 16 * (axisOmittedForcingNorm FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ))) ^ 2 := by
  rw [axisCommonScaleResidualBudget_constantFaceField_unit
    FiniteOrbitExample.model rect22 0 (1 / 2) (by norm_num)
    rect22_quarterMass_commonScale]
  norm_num
  ring

/-- Exact actual-response cap at mass one quarter.  This is not a small-error
comparison to the cell response `3`; it is the explicit bound supplied by the
constant-field trial with all remaining forcing retained. -/
theorem finiteOrbit_halfstream_axis0_massiveResponse_cap :
    |FiniteOrbitExample.model.massiveResponse (by norm_num : (0 : ℝ) < 1 / 4)
      (FiniteOrbitExample.model.phi 0)| ≤
    16 + 16 * (axisOmittedForcingNorm FiniteOrbitExample.model
      (constantFaceField (1 / 2 : ℝ))) ^ 2 := by
  have h := abs_massiveResponse_constantFaceField_unit
    FiniteOrbitExample.model rect22 0 (1 / 2) (by norm_num)
    rect22_quarterMass_commonScale
  norm_num at h ⊢
  ring_nf at h ⊢
  exact h


/-- At stream one half the full coarse energy is `3`, and its gap from the
actual tiled trial energy is exactly `3`, not zero. -/
theorem finiteOrbit_halfstream_axis0_cellEnergy_gap :
    |2 * FiniteOrbitExample.model.dissipativeSkewPair.hEnergy (1 / 4)
      (axisTiledTrial FiniteOrbitExample.model
        (constantFaceField (1 / 2 : ℝ)) rect22 0 1) -
      inner ℝ (axisDatum 0 1)
        (coarseOperator 1 one_pos (Rect.streamOperator rect22 (fun _ => (1 / 2 : ℝ)))
          (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22)
          (axisDatum 0 1))| = 3 := by
  have h := abs_two_hEnergy_sub_axisCoarse_constantFaceField_unit
    FiniteOrbitExample.model rect22 0 (1 / 2) (by norm_num)
    rect22_quarterMass_commonScale
  norm_num at h ⊢
  exact h

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream.Client
