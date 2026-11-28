import SquareIce.Analysis.ReversibleHeightSource

/-!
# Deterministic sign and finite-path client for `ReversibleHeightSource`

The diagonal environment is used only as explicit nonzero data checking the
canonical arrow/height signs.  No probability law, stationarity theorem, or
full-plane square-ice height estimate is constructed by this client.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

/-- The actual ice environment determined by `diagonalHeight x = x₁+x₂`. -/
def diagonalClientEnvironment : Environment :=
  arrowOfHeight diagonalHeight diagonalHeight_oneLipschitz

/-- Nonzero sign data: the two backward height increments are `+1`, while the
original drift components are `+1` and `-1`. -/
theorem diagonalClient_signs :
    backwardHeightIncrement 1 diagonalClientEnvironment = 1 ∧
    backwardHeightIncrement 0 diagonalClientEnvironment = 1 ∧
    drift 0 diagonalClientEnvironment = 1 ∧
    drift 1 diagonalClientEnvironment = -1 := by
  have hb1 := backwardHeightIncrement_one diagonalClientEnvironment
  have hb0 := backwardHeightIncrement_zero diagonalClientEnvironment
  have hd0 := drift_zero_height diagonalClientEnvironment
  have hd1 := drift_one_height diagonalClientEnvironment
  have hω1 (x : Lattice) : diagonalClientEnvironment.omega1 x = 1 := by
    simp [diagonalClientEnvironment, arrowOfHeight, diagonalHeight]
  have hω2 (x : Lattice) : diagonalClientEnvironment.omega2 x = -1 := by
    simp [diagonalClientEnvironment, arrowOfHeight, diagonalHeight]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb1]
    norm_num [hω1]
  · rw [hb0]
    norm_num [hω2]
  · simp [drift, hω1]
  · simp [drift, hω2]

/-- An explicit actual two-step eastward lattice path. -/
theorem diagonalClient_twoStepPath : SimpleWalkPath 2 0 (2, 0) := by
  apply SimpleWalkPath.cons (y := (1, 0))
  · exact SimpleWalkPath.cons (SimpleWalkPath.zero 0) (Or.inl rfl)
  · exact Or.inl rfl

/-- The pathwise estimate specializes to the explicit two-step client for
 every supplied stationary law. -/
theorem diagonalClient_V_le_four (D : StationaryModel) :
    |V D ((2, 0) - 0)| ≤ (2 : ℝ) ^ 2 :=
  abs_V_sub_le_sq_of_simpleWalkPath D diagonalClient_twoStepPath

end SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
