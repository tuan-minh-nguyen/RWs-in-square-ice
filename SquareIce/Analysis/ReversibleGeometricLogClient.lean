import SquareIce.Analysis.ReversibleGeometricLog

/-!
# Small executable checks for the simple-walk/geometric-clock package

These clients check the nonzero one-step moments and the stopped moments at
mass one. They do not use a periodic model and are not a substitute for the
square-ice height/resolvent identity.
-/

open MeasureTheory
open SquareIce.InfiniteVolume
open SquareIce.Analysis.ReversibleGeometricLog

namespace SquareIce.Analysis.ReversibleGeometricLogClient

/-- The first fixed-time simple walk has second and fourth moments both one. -/
theorem simpleWalk_one_step_second_and_fourth :
    (∫ z, sqNorm z ∂(simpleWalkLaw 1).toMeasure) = 1 ∧
      (∫ z, sqNorm z ^ 2 ∂(simpleWalkLaw 1).toMeasure) = 1 := by
  have hsecond := simpleWalk_second_moment 1
  have hfourth := simpleWalk_fourth_moment 1
  norm_num at hsecond hfourth ⊢
  exact ⟨hsecond, hfourth⟩

/-- At mass one, the geometric stopped walk has second moment two and fourth
moment eighteen, saturating the general fourth-moment bound `18 / λ²`. -/
theorem stoppedWalk_mass_one_second_and_fourth :
    (∫ z, sqNorm z ∂geometricStoppedWalkMeasure 1) = 2 ∧
      (∫ z, sqNorm z ^ 2 ∂geometricStoppedWalkMeasure 1) = 18 := by
  have hsecond := geometricStoppedWalkMeasure_second_moment
    (lambda := 1) (by norm_num)
  have hfourth := geometricStoppedWalkMeasure_fourth_moment
    (lambda := 1) (by norm_num)
  norm_num at hsecond hfourth ⊢
  exact ⟨hsecond, hfourth⟩

end SquareIce.Analysis.ReversibleGeometricLogClient
