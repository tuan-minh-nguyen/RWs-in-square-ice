/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FocalSlitCoarseMatrixArithmetic
import SquareIce.Analysis.CellJoinedGraph

/-! Concrete focal-slit coarse-matrix client on the actual `2 × 2` rectangle. -/

namespace SquareIce.FiniteCell.FocalSlitArithmetic.Client

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.JoukowskiTwoConstants
open SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.FocalSlitArithmetic

/-- Non-dyadic arithmetic used by the three focal masses. -/
theorem focalRatios_client :
    (5 / 3 : ℝ)⁻¹ = 3 / 5 ∧ (8 / 3 : ℝ)⁻¹ = 3 / 8 ∧
      (11 / 3 : ℝ)⁻¹ = 3 / 11 ∧ |(11 / 3 : ℝ) - 1| = 8 / 3 := by
  norm_num

/-- At the actual `2 × 2` rectangle, the left potential diagonal, one centre
off-diagonal, the right potential and flux diagonals, and one mixed entry have
the displayed exact values.  The stream is the legitimate zero rectangular
stream, while the evaluated matrix entries are not all zero. -/
theorem zeroStream_rect22_client :
    (coarseMatrix datum2Basis (5 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) = 5 / 3) ∧
    (coarseMatrix datum2Basis (8 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 1) = 0) ∧
    (coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) = 11 / 3) ∧
    (coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inr 0) (Sum.inr 0) = 3 / 11) ∧
    (coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inr 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using zeroStream_focal_left_pp rect22 (by norm_num) 0 0
  · simpa using zeroStream_focal_centre_pp rect22 (by norm_num) 0 1
  · simpa using zeroStream_focal_right_pp rect22 (by norm_num) 0 0
  · simpa using zeroStream_focal_right_qq rect22 (by norm_num) 0 0
  · exact zeroStream_coarseMatrix_datum2_pq rect22 (11 / 3 : ℝ) (by norm_num) 0 1

/-- Strict nonzero client: the actual right-focal potential diagonal is more
than two away from the identity, with exact error `8/3`. -/
theorem zeroStream_rect22_strict_client :
    |coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) -
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (Sum.inl 0) (Sum.inl 0)| = 8 / 3 ∧
    2 < |coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) -
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (Sum.inl 0) (Sum.inl 0)| := by
  rw [zeroStream_focal_right_pp]
  norm_num [Matrix.one_apply]

/-- Equality client for the sharp weighted budget: at the focal centre the
weighted potential diagonal is exactly one, and the displayed left-potential
and right-flux errors attain `3/8`. -/
theorem zeroStream_rect22_weighted_client :
    Real.sqrt (3 / 8) * coarseMatrix datum2Basis (8 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) * Real.sqrt (3 / 8) = 1 ∧
    |Real.sqrt (3 / 8) * coarseMatrix datum2Basis (5 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inl 0) (Sum.inl 0) * Real.sqrt (3 / 8) - 1| = 3 / 8 ∧
    |Real.sqrt (55 / 24) * coarseMatrix datum2Basis (11 / 3 : ℝ) (by norm_num)
      (Rect.streamOperator rect22 (fun _ => 0)) (datumConstant rect22)
      (Rect.potZero rect22) (Rect.solZero rect22)
      (Sum.inr 0) (Sum.inr 0) * Real.sqrt (55 / 24) - 1| = 3 / 8 := by
  have hwp : Real.sqrt (3 / 8 : ℝ) * Real.sqrt (3 / 8 : ℝ) = 3 / 8 := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ (3 / 8 : ℝ) by norm_num)
  have hwq : Real.sqrt (55 / 24 : ℝ) * Real.sqrt (55 / 24 : ℝ) = 55 / 24 := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ (55 / 24 : ℝ) by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [zeroStream_focal_centre_pp]
    simp only [ite_true]
    calc
      _ = (Real.sqrt (3 / 8 : ℝ) * Real.sqrt (3 / 8 : ℝ)) * (8 / 3 : ℝ) := by ring
      _ = 1 := by rw [hwp]; norm_num
  · rw [zeroStream_focal_left_pp]
    simp only [ite_true]
    have heq : Real.sqrt (3 / 8 : ℝ) * (5 / 3 : ℝ) * Real.sqrt (3 / 8 : ℝ) - 1 =
        -(3 / 8 : ℝ) := by
      calc
        _ = (Real.sqrt (3 / 8 : ℝ) * Real.sqrt (3 / 8 : ℝ)) * (5 / 3 : ℝ) - 1 := by ring
        _ = _ := by rw [hwp]; norm_num
    rw [heq]
    norm_num
  · rw [zeroStream_focal_right_qq]
    simp only [ite_true]
    have heq : Real.sqrt (55 / 24 : ℝ) * (3 / 11 : ℝ) *
        Real.sqrt (55 / 24 : ℝ) - 1 = -(3 / 8 : ℝ) := by
      calc
        _ = (Real.sqrt (55 / 24 : ℝ) * Real.sqrt (55 / 24 : ℝ)) * (3 / 11 : ℝ) - 1 := by ring
        _ = _ := by rw [hwq]; norm_num
    rw [heq]
    norm_num

end
end SquareIce.FiniteCell.FocalSlitArithmetic.Client
