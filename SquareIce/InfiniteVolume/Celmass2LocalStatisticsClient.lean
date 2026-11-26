/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.Celmass2LocalStatistics
import SquareIce.Analysis.ConstantStreamCommonScale
import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Analysis.CellJoinedGraph

/-!
# Nonzero-stream client of the local `celmass2` statistics

The client uses the native `2 x 2` cell, the actual sixteen-environment
square-ice orbit and the nonzero constant stream `1/4`. At unit datum and rate
its exact `celiso` defect is `1/2`. The local second-moment consequences are
therefore genuinely instantiated, while the omitted full-height forcing is not
set to zero. This fixed cell is not a changing-cell or small-mass estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial.Celmass2LocalStatistics.Client

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CellGrid.Rect
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.Celmass2LocalStatistics
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.FiniteCell.CellIsotropy

noncomputable section

/-- The stream on the client's native cell is nonzero. -/
theorem rect22_quarterstream_cellOperator_ne_zero
    (a : Environment × GridOffset rect22) :
    Rect.streamOperator rect22
      (fieldCellFaceData (constantFaceField (1 / 4 : ℝ)) rect22 a 0) ≠ 0 := by
  rw [constantFaceField_cellData]
  exact streamOperator_const_ne_zero rect22 (by norm_num)

/-- Exact `celiso` identity at stream `1/4`: the defect is `1/2`. -/
theorem finiteOrbit_quarterstream_celiso :
    ∫ a, inner ℝ (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0))
      (coarseOperator 1 one_pos (Rect.streamOperator rect22
        (fieldCellFaceData (constantFaceField (1 / 4 : ℝ)) rect22 a 0))
        (datumConstant rect22) (Rect.potZero rect22) (Rect.solZero rect22)
          (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0)))
      ∂jointLaw FiniteOrbitExample.model rect22 =
        2 * (1 : ℝ) + 1 * (1 / 2 : ℝ) / 2 := by
  have h := integral_celiso_constantFaceField_unit
    FiniteOrbitExample.model rect22 0 (1 / 4 : ℝ)
  norm_num [axisDatum] at h ⊢
  exact h

/-- The exact corrector-gradient statistic vanishes for this nonzero constant
stream, although its coarse cell operator and omitted full height do not. -/
theorem finiteOrbit_quarterstream_cellGradient :
    celmass2CellGradient FiniteOrbitExample.model
      (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
      (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0)) = 0 := by
  change axisDirichletEnergy FiniteOrbitExample.model
    (constantFaceField (1 / 4 : ℝ)) rect22 0 1 = 0
  exact axisDirichletEnergy_constantFaceField
    FiniteOrbitExample.model rect22 0 1 (1 / 4 : ℝ)

/-- The local trial-potential estimate is genuinely instantiated: its explicit
upper bound is `8` on the native cell. -/
theorem finiteOrbit_quarterstream_trial_norm_sq_le_eight :
    ‖augmentedTiledTrial FiniteOrbitExample.model
      (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
      (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0))‖ ^ 2 ≤ 8 := by
  have h := augmentedTiledTrial_norm_sq_le_commonScale_of_celiso
    FiniteOrbitExample.model (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
    (s := (1 : ℝ)) (d := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (axisVector 0) (axisVector_norm_sq 0) finiteOrbit_quarterstream_celiso
  norm_num [rect22] at h ⊢
  exact h

/-- The complete two-component residual-current estimate is instantiated at
upper bound four; no component is dropped. -/
theorem finiteOrbit_quarterstream_currentSq_le_half :
    celmass2CurrentSq FiniteOrbitExample.model
      (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
      (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0)) ≤ 1 / 2 := by
  have h := eight_nu_mul_celmass2CurrentSq_le_of_celiso
    FiniteOrbitExample.model (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
    (s := (1 : ℝ)) (d := (1 / 2 : ℝ)) (axisVector 0) (axisVector_norm_sq 0)
    finiteOrbit_quarterstream_celiso
  norm_num at h ⊢
  nlinarith

/-- The common-scale mass relation for the native `2 x 2` cell. -/
theorem rect22_quarterMass_unitScale :
    (1 / 4 : ℝ) * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 1 := by
  norm_num

/-- The actual joint primal budget is at most six at the common-scale mass
`1/4`; this follows from `celiso`, not from assuming a response bound. -/
theorem finiteOrbit_quarterstream_primal_le_six :
    celmass2Primal FiniteOrbitExample.model
      (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
      (FiniteCell.pair (axisVector 0) ((1 : ℝ) • axisVector 0)) (1 / 4 : ℝ) ≤ 6 := by
  have h := celmass2Primal_le_commonScale_of_celiso
    FiniteOrbitExample.model (constantFaceField (1 / 4 : ℝ)) rect22 1 one_pos
    (s := (1 : ℝ)) (d := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (axisVector 0) (axisVector_norm_sq 0)
    (lambda := (1 / 4 : ℝ)) (r := (2 : ℝ)) (by norm_num) (by norm_num)
    rect22_quarterMass_unitScale (by norm_num [rect22])
    finiteOrbit_quarterstream_celiso
  norm_num at h ⊢
  exact h

end

end SquareIce.InfiniteVolume.StationaryCellTrial.Celmass2LocalStatistics.Client
