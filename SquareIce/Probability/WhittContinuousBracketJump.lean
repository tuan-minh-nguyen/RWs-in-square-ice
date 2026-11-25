import SquareIce.Probability.WhittCorrectedBrownianApplication

/-!
# Continuous brackets have no Whitt bracket jumps

Whitt's maximal-jump condition on a predictable covariation is automatic for a
continuous bracket. This module proves that fact for the exact
`realPathMaxJump` used by the square-ice application and packages the resulting
`CorrectedBracketJumpCondition`.

The result does not construct a continuous predictable covariation or prove its
normalized convergence. It removes only the separate bracket-jump premise when
such a covariation is continuous, as are the time-integral brackets in the
source argument.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- A continuous real path has zero maximum strict-left jump at every
nonnegative horizon. At horizon zero the index set is empty, and Lean's
`Real.sSup_empty` convention gives the same value. -/
theorem realPathMaxJump_eq_zero_of_continuous
    (X : ℝ≥0 → ℝ) (T : ℝ≥0) (hX : Continuous X) :
    realPathMaxJump X T = 0 := by
  have hleft (t : ℝ≥0) : Function.leftLim X t = X t :=
    hX.continuousAt.continuousWithinAt.leftLim_eq
  simp only [realPathMaxJump, hleft, sub_self, abs_zero]
  cases isEmpty_or_nonempty (Set.Ioc (0 : ℝ≥0) T)
  · rw [Set.range_eq_empty, Real.sSup_empty]
  · rw [Set.range_const, csSup_singleton]

/-- Pointwise left-continuity is already sufficient: no right-continuity or
global continuity is needed to make every strict-left jump vanish. -/
theorem realPathMaxJump_eq_zero_of_continuousWithinAt
    (X : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hX : ∀ t : ℝ≥0, ContinuousWithinAt X (Set.Iic t) t) :
    realPathMaxJump X T = 0 := by
  have hleft (t : ℝ≥0) : Function.leftLim X t = X t := (hX t).leftLim_eq
  simp only [realPathMaxJump, hleft, sub_self, abs_zero]
  cases isEmpty_or_nonempty (Set.Ioc (0 : ℝ≥0) T)
  · rw [Set.range_eq_empty, Real.sSup_empty]
  · rw [Set.range_const, csSup_singleton]

/-- A pointwise continuous predictable-covariation family satisfies Whitt's
bracket maximal-jump condition exactly. Both the integrability clause and the
limit clause reduce to the zero function; no probability-law or normalization
hypothesis is needed. -/
theorem correctedBracketJumpCondition_of_continuous
    (B : ℕ → InfiniteVolume.Axis → InfiniteVolume.Axis → ℝ≥0 →
      (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice)))
    (hB : ∀ n i j z, Continuous (fun t => B n i j t z)) :
    CorrectedBracketJumpCondition B P := by
  constructor
  · intro n i j T
    have hzero : (fun z => realPathMaxJump (fun t => B n i j t z) T) =
        (fun _ => 0) := by
      funext z
      exact realPathMaxJump_eq_zero_of_continuous _ T (hB n i j z)
    rw [hzero]
    exact integrable_zero _ _ _
  · intro i j T hT
    have hzero : (fun n => ∫ z, realPathMaxJump (fun t => B n i j t z) T ∂P) =
        (fun _ => 0) := by
      funext n
      apply integral_eq_zero_of_ae
      filter_upwards with z
      exact realPathMaxJump_eq_zero_of_continuous _ T (hB n i j z)
    rw [hzero]
    exact tendsto_const_nhds

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
