/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeSuccessorBandCoercivity
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrectorClient

/-!
# Nonzero corner client of the coercive band-source dictionary

The existing certified corner minimizers give a nonzero zero-boundary cell
corrector.  Specializing the coercive estimate shows that the complete old
potential/old residual band forcing must be strictly positive.  The residual
increment estimate is instantiated separately, including its unavoidable band
image of the old potential.  This corner datum is a deterministic compatible
cell example, not a claim about a square-ice dyadic band or a changing scale.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- The literal corner band forcing controls the nonzero Dirichlet-corrector
square, with `ν = 1` and no dropped old-residual term. -/
theorem corner_coercive_band_bound :
    ‖Rect.dirichletGradient cell22
        (localPotential cell22 1 one_pos cornerHeight cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum)‖ ^ 2 ≤
      ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum))‖ ^ 2 +
        ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.snd (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum) -
            Rect.streamOperator cell22 (fun _ => 0)
              (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)))‖ ^ 2 := by
  simpa only [zero_add, one_pow, inv_one, one_mul] using
    (local_dirichletGradient_sub_sq_le_band_forcing
      cell22 1 one_pos (fun _ => 0) cornerHeight cornerDatum)

/-- The corner is a genuinely nonzero band-source client: because its actual
corrector gradient is nonzero, the complete forcing on the right of the
coercive estimate is strictly positive. -/
theorem corner_band_forcing_sq_pos :
    0 < ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum))‖ ^ 2 +
        ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.snd (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum) -
            Rect.streamOperator cell22 (fun _ => 0)
              (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)))‖ ^ 2 := by
  apply lt_of_lt_of_le _ corner_coercive_band_bound
  exact sq_pos_of_pos (norm_pos_iff.mpr corner_dirichletGradient_difference_ne_zero)

/-- The actual normalized residual difference satisfies the same dictionary,
with the additional old-potential band image and exact factor two retained. -/
theorem corner_residual_sub_sq_le_band_forcing :
    ‖FiniteCell.residual 1 (Rect.streamOperator cell22 cornerHeight)
          (localPrimalMinimizer cell22 1 one_pos cornerHeight cornerDatum) -
        FiniteCell.residual 1 (Rect.streamOperator cell22 (fun _ => 0))
          (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)‖ ^ 2 ≤
      2 * ((‖Rect.streamOperator cell22 cornerHeight
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum))‖ ^ 2 +
        ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.snd (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum) -
            Rect.streamOperator cell22 (fun _ => 0)
              (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)))‖ ^ 2) +
        ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum))‖ ^ 2) := by
  simpa only [localPrimalMinimizer, ← Rect.streamOperator_add, zero_add,
    one_pow, inv_one, one_mul, mul_one] using
    (minimizer_residual_sub_sq_le_band_forcing 1 one_pos
      (Rect.streamOperator cell22 (fun _ => 0)) (Rect.streamOperator cell22 cornerHeight)
      (FiniteCell.Grid.stream_skewAdjoint cell22 (fun _ => 0))
      (FiniteCell.Grid.stream_skewAdjoint cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) cornerDatum)

/-- Nonzero compatible client package: positive complete band forcing and the
independently certified nonzero zero-boundary corrector difference. -/
theorem corner_nonzero_coercive_band_client :
    (0 < ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum))‖ ^ 2 +
        ‖Rect.streamOperator cell22 cornerHeight
          (WithLp.snd (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum) -
            Rect.streamOperator cell22 (fun _ => 0)
              (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)))‖ ^ 2) ∧
      Rect.dirichletGradient cell22
        (localPotential cell22 1 one_pos cornerHeight cornerDatum -
          localPotential cell22 1 one_pos (fun _ => 0) cornerDatum) ≠ 0 :=
  ⟨corner_band_forcing_sq_pos, corner_dirichletGradient_difference_ne_zero⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.Client
