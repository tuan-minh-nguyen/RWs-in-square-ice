/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.BandForcingIncrementObstruction
import SquareIce.Components.ActualFiniteOrbitBand

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Finite-orbit client of the band-increment obstruction

The actual sixteen-environment finite orbit carries a nonzero constant
finite-range covariant field.  At unit rate and unit potential datum its three
native band-increment budgets vanish, the complete coercive source is four,
and yet the actual old/new Dirichlet difference is zero.  The constant field
is not asserted to be an actual normalized dyadic square-ice band; the client
only rules out deriving source smallness from increment budgets alone.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.ConstantStreamResponse FiniteCell.CelisoCorner

noncomputable section

/-- A single actual finite-orbit example discharges every compatibility and
nonzeroness condition in the obstruction, for arbitrary common-scale `C,r,s`.
The positive upper-bound source and zero true corrector are stated separately. -/
theorem finiteOrbit_constant_unit_obstruction (C r s : ℝ) :
    let Q := potentialDatum ![1, 0]
    let X₀ := localPrimalMinimizer cell22 1 one_pos (fun _ => 0) Q
    let xi : Axis → ℝ := fun _ => 1
    let N4 := bandFaceL4 FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model (constantFaceField 1))
    let N2 := bandAxisL2 FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model (constantFaceField 1)) xi
    N4 = 0 ∧ N2 = 0 ∧
      (‖Rect.streamOperator cell22 (fun _ => 1) (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator cell22 (fun _ => 1)
          (WithLp.snd X₀ - Rect.streamOperator cell22 (fun _ => 0) (WithLp.fst X₀))‖ ^ 2 = 4) ∧
      Rect.dirichletGradient cell22
        (localPotential cell22 1 one_pos (fun _ => (0 : ℝ) + 1) Q -
          localPotential cell22 1 one_pos (fun _ => 0) Q) = 0 ∧
      Rect.streamOperator cell22 (fun _ => (1 : ℝ)) ≠ 0 ∧
      ¬ (‖Rect.streamOperator cell22 (fun _ => 1) (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator cell22 (fun _ => 1)
          (WithLp.snd X₀ - Rect.streamOperator cell22 (fun _ => 0) (WithLp.fst X₀))‖ ^ 2 ≤
        C * ((256 / (1 : ℝ)) * (r * s * N4) ^ 2 + 4 * (r * s * N2) ^ 2)) := by
  dsimp only
  refine ⟨constantFaceField_bandFaceL4_zero FiniteOrbitExample.model 1,
    constantFaceField_bandAxisL2_zero FiniteOrbitExample.model 1 (fun _ => 1),
    constantStream_unitPotential_bandForcing_eq_four cell22,
    constantStream_dirichletDifference_zero cell22 1 (potentialDatum ![1, 0]),
    FiniteCell.ConstantStreamResponse.streamOperator_const_ne_zero cell22 one_ne_zero,
    ?_⟩
  exact constantStream_bandForcing_not_le_commonScale_increment_budget
    FiniteOrbitExample.model cell22 1 ![1, 0] C r s (fun _ => 1)
    one_ne_zero (by norm_num)

/-- Literal-field client: the old cell, next-band cell, strong cutoff and two
native amplitudes all use the same `constantFaceField`, with independent phase,
grid offset and anchor left untouched. -/
theorem finiteOrbit_literalField_obstruction
    (a : Environment × GridOffset cell22) (x : Lattice) (C r s : ℝ) :
    let g₀ := fieldCellFaceData (constantFaceField 0) cell22 a x
    let gb := fieldCellFaceData (constantFaceField 1) cell22 a x
    let Q := potentialDatum ![1, 0]
    let X₀ := localPrimalMinimizer cell22 1 one_pos g₀ Q
    let K₀ := Rect.streamOperator cell22 g₀
    let Kb := Rect.streamOperator cell22 gb
    let xi : Axis → ℝ := fun _ => 1
    let N4 := bandFaceL4 FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model (constantFaceField 1))
    let N2 := bandAxisL2 FiniteOrbitExample.model
      (StationaryModel.cutoffFace FiniteOrbitExample.model (constantFaceField 1)) xi
    N4 = 0 ∧ N2 = 0 ∧
      (‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 = 4) ∧
      Rect.dirichletGradient cell22
        (localPotential cell22 1 one_pos (fun f => g₀ f + gb f) Q -
          localPotential cell22 1 one_pos g₀ Q) = 0 ∧
      Kb ≠ 0 ∧
      ¬ (‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ≤
        C * ((256 / (1 : ℝ)) * (r * s * N4) ^ 2 + 4 * (r * s * N2) ^ 2)) := by
  dsimp only
  refine ⟨constantFaceField_bandFaceL4_zero FiniteOrbitExample.model 1,
    constantFaceField_bandAxisL2_zero FiniteOrbitExample.model 1 (fun _ => 1),
    constantFaceField_unitPotential_bandForcing_eq_four cell22 a x,
    constantFaceField_successor_dirichletDifference_zero cell22 a x 1
      (potentialDatum ![1, 0]), ?_, ?_⟩
  · simpa only [constantFaceField_cellData] using
      (FiniteCell.ConstantStreamResponse.streamOperator_const_ne_zero cell22 one_ne_zero)
  · exact constantFaceField_successor_not_le_commonScale_increment_budget
      FiniteOrbitExample.model cell22 a x 1 ![1, 0] C r s (fun _ => 1)
      one_ne_zero (by norm_num)

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction.Client

open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction.Client

#check @finiteOrbit_constant_unit_obstruction
#check @finiteOrbit_literalField_obstruction
#print axioms finiteOrbit_constant_unit_obstruction
#print axioms finiteOrbit_literalField_obstruction
