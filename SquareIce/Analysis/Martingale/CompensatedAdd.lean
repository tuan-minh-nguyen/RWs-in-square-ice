import SquareIce.Analysis.Martingale.JumpFourth
import SquareIce.Analysis.Occupation.OccupationSimultaneous

/-! # Additivity of the compensated jumps in the cell datum

We evaluate the two coordinates and their sum on the same sequence of
offsets and the same walk. Linearity of the minimizing gradient is preserved
by the boundary weights, the signed increments and the compensator.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private lemma cellGradientData_sub (W : Rect) (P Q : Datum2) (H : Lattice → ℝ) :
    cellGradientData W 1 one_pos (P-Q) H = fun θ x =>
      cellGradientData W 1 one_pos P H θ x - cellGradientData W 1 one_pos Q H θ x := by
  funext θ x
  unfold cellGradientData localGradient localPrimalMinimizer
  rw [← primalMinimizerMap_apply, map_sub]
  rfl

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P Q : Datum2)

theorem commonGradient_add (i : Axis) (a : CommonEnvironment U) :
    commonGradient U n R (P+Q) i a =
      commonGradient U n R P i a + commonGradient U n R Q i a := by
  apply sub_eq_iff_eq_add.mp
  rw [← commonTranslate_zero U a]
  simp only [commonGradient_translate, tiledGradientData]
  have hs := cellGradientData_sub (U n) (P+Q) Q ((planarAugmentedFaceField R).toFun a.1)
  rw [add_sub_cancel_right] at hs
  rw [hs]
  fin_cases i
  · exact (gluedCellHorizontalData_sub _ _ _ _ _).symm
  · exact (gluedCellVerticalData_sub _ _ _ _ _).symm

theorem commonSignedJump_add (a : CommonEnvironment U) (c : Choice) :
    commonSignedJump U (commonGradient U n R (P+Q)) a c =
      commonSignedJump U (commonGradient U n R P) a c +
      commonSignedJump U (commonGradient U n R Q) a c := by
  unfold commonSignedJump
  split <;> simp only [commonGradient_add, neg_add]

theorem commonJumpDrift_add (a : CommonEnvironment U) :
    commonJumpDrift U (commonGradient U n R (P+Q)) a =
      commonJumpDrift U (commonGradient U n R P) a +
      commonJumpDrift U (commonGradient U n R Q) a := by
  simp only [commonJumpDrift, commonSignedJump_add, mul_add, Finset.sum_add_distrib]

/-- The identity holds for all paths, including at the jump times. -/
theorem commonCompensatedSum_add (a : CommonEnvironment U) (start : Lattice)
    (t : ℝ) (z : QuenchedSpace) :
    commonCompensatedSum U (commonGradient U n R (P+Q)) a start t z =
      commonCompensatedSum U (commonGradient U n R P) a start t z +
      commonCompensatedSum U (commonGradient U n R Q) a start t z := by
  have hi (D : Datum2) : Integrable (fun u =>
      commonJumpDrift U (commonGradient U n R D)
        (commonTranslate U (walkState start z.2 ((realizedJumpClock z.1).count u)) a))
      (volume.restrict (Ioc 0 t)) :=
    (realizedJumpClock z.1).integrableOn_Ioc_subordinate
      (fun k => commonJumpDrift U (commonGradient U n R D)
        (commonTranslate U (walkState start z.2 k) a))
  simp only [commonCompensatedSum, commonJumpSum, commonSignedJump_add, Finset.sum_add_distrib,
    commonOccupation, commonJumpDrift_add]
  rw [integral_add (hi P) (hi Q)]
  abel

lemma diagonal_jumpDatum (s : ℝ) :
    pair (occupationDirection 2) (s • occupationDirection 2) = jumpDatum s 0 + jumpDatum s 1 := by
  change pair (EuclideanSpace.single 0 (1:ℝ) + EuclideanSpace.single (ι := Fin 2) 1 1)
    (s • (EuclideanSpace.single 0 (1:ℝ) + EuclideanSpace.single (ι := Fin 2) 1 1)) = _
  rw [smul_add]
  rfl

theorem commonCompensatedSum_diagonal (s : ℝ) (a : CommonEnvironment U) (start : Lattice)
    (t : ℝ) (z : QuenchedSpace) :
    commonCompensatedSum U (commonGradient U n R
      (pair (occupationDirection 2) (s • occupationDirection 2))) a start t z =
      commonCompensatedSum U (commonGradient U n R (jumpDatum s 0)) a start t z +
      commonCompensatedSum U (commonGradient U n R (jumpDatum s 1)) a start t z := by
  rw [diagonal_jumpDatum, commonCompensatedSum_add]

end
end SquareIce.FiniteCell.ShortInterval
