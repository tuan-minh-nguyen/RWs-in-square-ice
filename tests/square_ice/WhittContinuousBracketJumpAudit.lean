import SquareIce.Probability.WhittContinuousBracketJump

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathMaxJump_eq_zero_of_continuous
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathMaxJump_eq_zero_of_continuous

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathMaxJump_eq_zero_of_continuousWithinAt
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.realPathMaxJump_eq_zero_of_continuousWithinAt

#check @SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedBracketJumpCondition_of_continuous
#print axioms SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication.correctedBracketJumpCondition_of_continuous

/-- A nonconstant continuous client, at both a positive and the empty horizon. -/
example (T : ℝ≥0) : realPathMaxJump (fun t : ℝ≥0 => (t : ℝ) ^ 2) T = 0 := by
  apply realPathMaxJump_eq_zero_of_continuous
  fun_prop

example : realPathMaxJump (fun t : ℝ≥0 => (t : ℝ) ^ 2) 0 = 0 := by
  apply realPathMaxJump_eq_zero_of_continuous
  fun_prop

/-- The packaged client consumes exactly the continuity of every bracket path. -/
example
    (B : ℕ → InfiniteVolume.Axis → InfiniteVolume.Axis → ℝ≥0 →
      (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice)))
    (hB : ∀ n i j z, Continuous (fun t => B n i j t z)) :
    CorrectedBracketJumpCondition B P :=
  correctedBracketJumpCondition_of_continuous B P hB

/-- The continuous identity-covariance bracket is a concrete instance. -/
example (P : Measure (RateTwoClockSpace × (ℕ → Choice))) :
    CorrectedBracketJumpCondition
      (fun _n i j t _z => if i = j then (t : ℝ) else 0) P := by
  apply correctedBracketJumpCondition_of_continuous
  intro n i j z
  by_cases hij : i = j <;> simp [hij] <;> fun_prop

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
