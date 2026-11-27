/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.BandForcingAbsoluteDatum

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Sharp and nonconstant clients of the absolute band-datum estimate
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum.Client

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.ConstantStreamResponse FiniteCell.CelisoCorner

noncomputable section

/-- With zero old stream, unit rate and pure potential datum, the complete
old-minimizer factor is just the squared datum norm. -/
theorem zeroStream_oldMinimizer_potentialDatum_factor
    (U : Rect) (p : Fin 2 → ℝ) :
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos (fun _ => 0) Q
    let K₀ := Rect.streamOperator U (fun _ => 0)
    ‖WithLp.fst X₀‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2 =
      p 0 ^ 2 + p 1 ^ 2 := by
  dsimp only
  have hold : localPrimalMinimizer U 1 one_pos (fun _ => 0) (potentialDatum p) =
      constantMap (datumConstant U) (potentialDatum p) :=
    FiniteCell.CellIsotropy.grid_primalMinimizer_zero U 1 one_pos (potentialDatum p)
  rw [hold]
  simp only [inv_one, one_pow, one_mul, potentialDatum, constantMap,
    withLp_fst_pair, withLp_snd_pair, FiniteCell.Grid.datumConstant,
    LinearMap.coe_mk, AddHom.coe_mk, map_zero]
  change ‖Rect.constantField U p‖ ^ 2 +
    ‖0 - Rect.streamOperator U (fun _ => 0) (Rect.constantField U p)‖ ^ 2 = _
  rw [FiniteCell.CellIsotropy.streamOperator_zero]
  simp only [LinearMap.zero_apply, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Rect.constantField_norm_sq]

/-- The absolute-datum estimate is an equality for every constant new stream
and every pure potential datum.  Thus neither its absolute envelope nor the
factor four in the grid operator estimate can be discarded in general. -/
theorem constantStream_absoluteDatum_bound_is_exact
    (U : Rect) (c : ℝ) (p : Fin 2 → ℝ) :
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos (fun _ => 0) Q
    let K₀ := Rect.streamOperator U (fun _ => 0)
    let Kb := Rect.streamOperator U (fun _ => c)
    ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 =
      4 * |c| ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  dsimp only
  rw [constantStream_bandForcing_potentialDatum]
  rw [zeroStream_oldMinimizer_potentialDatum_factor]
  rw [sq_abs]

/-- The same sharpness certificate uses the actual bounded covariant constant
field to form both the old cell and the next-band cell. -/
theorem constantFaceField_absoluteDatum_bound_is_exact
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice)
    (c : ℝ) (p : Fin 2 → ℝ) :
    let g₀ := fieldCellFaceData (constantFaceField 0) U a x
    let gb := fieldCellFaceData (constantFaceField c) U a x
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 =
      4 * |c| ^ 2 * (‖WithLp.fst X₀‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖WithLp.snd X₀ - K₀ (WithLp.fst X₀)‖ ^ 2) := by
  simpa only [constantFaceField_cellData] using
    constantStream_absoluteDatum_bound_is_exact U c p

/-- The nonconstant one-corner stream has absolute face envelope one. -/
theorem cornerHeight_abs_le_one (f : Rect.Face cell22) :
    |cornerHeight f| ≤ 1 := by
  unfold cornerHeight
  split_ifs <;> norm_num

/-- The one-corner stream is genuinely nonconstant. -/
theorem cornerHeight_nonconstant :
    cornerHeight (0, 0) ≠ cornerHeight (1, 1) := by
  norm_num [cornerHeight]

/-- The one-corner image of the unit potential field is nonzero. -/
theorem cornerStream_unitPotential_ne_zero :
    Rect.streamOperator cell22 cornerHeight
      (Rect.constantField cell22 ![1, 0]) ≠ 0 := by
  rw [cornerStreamOperator_apply]
  intro hzero
  have h00 := congrFun hzero (Sum.inr (0, 0))
  norm_num [cornerStreamMap, cornerA, cornerB, Rect.faceA, Rect.faceB,
    Rect.constantField, mkEdge] at h00

/-- A nonconstant, nonzero-source instance of the new estimate.  Its complete
forcing is at most four, with no constant-field or increment-vanishing
assumption used in the proof. -/
theorem cornerHeight_bandForcing_pos_and_le_four :
    let Q := potentialDatum ![1, 0]
    let X₀ := localPrimalMinimizer cell22 1 one_pos (fun _ => 0) Q
    let K₀ := Rect.streamOperator cell22 (fun _ => 0)
    let Kb := Rect.streamOperator cell22 cornerHeight
    0 < ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ∧
      ‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ≤ 4 := by
  dsimp only
  have hold : localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
      (potentialDatum ![1, 0]) =
      constantMap (datumConstant cell22) (potentialDatum ![1, 0]) :=
    FiniteCell.CellIsotropy.grid_primalMinimizer_zero cell22 1 one_pos
      (potentialDatum ![1, 0])
  have hbound := local_bandForcing_sq_le_faceEnvelope_oldMinimizer
    cell22 1 one_pos (fun _ => 0) cornerHeight (potentialDatum ![1, 0])
      1 cornerHeight_abs_le_one
  dsimp only at hbound
  have hne : Rect.streamOperator cell22 cornerHeight
      (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
        (potentialDatum ![1, 0]))) ≠ 0 := by
    rw [hold]
    exact cornerStream_unitPotential_ne_zero
  have hpos : 0 < ‖Rect.streamOperator cell22 cornerHeight
      (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
        (potentialDatum ![1, 0])))‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hrest : 0 ≤ (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator cell22 cornerHeight
      (WithLp.snd (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
        (potentialDatum ![1, 0])) -
        Rect.streamOperator cell22 (fun _ => 0)
          (WithLp.fst (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
            (potentialDatum ![1, 0]))))‖ ^ 2 := by positivity
  refine ⟨lt_of_lt_of_le hpos (le_add_of_nonneg_right hrest), ?_⟩
  calc
    _ ≤ 4 * (1 : ℝ) ^ 2 * (‖WithLp.fst
          (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
            (potentialDatum ![1, 0]))‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖WithLp.snd
          (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
            (potentialDatum ![1, 0])) -
          Rect.streamOperator cell22 (fun _ => 0) (WithLp.fst
            (localPrimalMinimizer cell22 1 one_pos (fun _ => 0)
              (potentialDatum ![1, 0])))‖ ^ 2) := hbound
    _ = 4 := by rw [zeroStream_oldMinimizer_potentialDatum_factor]; norm_num

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteDatum.Client
