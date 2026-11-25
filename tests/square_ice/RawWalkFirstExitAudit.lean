import SquareIce.Probability.RawWalkFirstExit

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk.RawWalkFirstExitAudit

open InfiniteVolume
open SquareIce.FullPlaneWalk

#check @rawFirstExit
#print axioms rawFirstExit
#check @rawFirstExit_eq_coe_iff
#print axioms rawFirstExit_eq_coe_iff
#check @rawFirstExit_eq_top_iff
#print axioms rawFirstExit_eq_top_iff
#check @norm_rawDisplacement_firstExit_lt_add_one
#print axioms norm_rawDisplacement_firstExit_lt_add_one
#check @rawFirstExit_walkState_mem_enlargedBall
#print axioms rawFirstExit_walkState_mem_enlargedBall
#check @dist_walkState_start_lt_of_lt_rawFirstExit
#print axioms dist_walkState_start_lt_of_lt_rawFirstExit
#check @le_dist_walkState_start_rawFirstExit
#print axioms le_dist_walkState_start_rawFirstExit
#check @measurable_rawFirstExit
#print axioms measurable_rawFirstExit
#check @rawExitWithin
#print axioms rawExitWithin
#check @mem_rawExitWithin_iff
#print axioms mem_rawExitWithin_iff
#check @measurableSet_rawExitWithin
#print axioms measurableSet_rawExitWithin
#check @rawExitWithin_mono
#print axioms rawExitWithin_mono
#check @realizedRawExitEvent
#print axioms realizedRawExitEvent
#check @mem_realizedRawExitEvent_iff
#print axioms mem_realizedRawExitEvent_iff
#check @measurableSet_realizedRawExitEvent
#print axioms measurableSet_realizedRawExitEvent
#check @realizedRawExitEvent_mono
#print axioms realizedRawExitEvent_mono
#check @exists_realizedFirstExit_walkState_mem_enlargedBall
#print axioms exists_realizedFirstExit_walkState_mem_enlargedBall

-- Direct numerical-radius and actual realized-time clients.

-- Non-vacuity at a concrete radius: every unit-step path first exits at index one.
example (start : Lattice) (C : ℕ → Choice) :
    rawFirstExit (1 / 2) start C = ((1 : ℕ) : WithTop ℕ) := by
  have hnorm : ‖SquareIce.euclideanEmbed (displacement start C 1)‖ = 1 := by
    have h := unitStep_increment_norm (isUnitStepPath_displacement start C) 0
    simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using h
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · rw [hnorm]
    norm_num
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [displacement_zero, SquareIce.euclideanEmbed_zero]
example (start : Lattice) (C : ℕ → Choice) (k j : ℕ)
    (hk : rawFirstExit 3 start C = (k : WithTop ℕ)) (hj : j < k) :
    dist (SquareIce.euclideanEmbed (walkState start C j))
        (SquareIce.euclideanEmbed start) < 3 ∧
      SquareIce.euclideanEmbed (walkState start C k) ∈
        Metric.ball (SquareIce.euclideanEmbed start) (3 + 1) :=
  ⟨dist_walkState_start_lt_of_lt_rawFirstExit hk hj,
    rawFirstExit_walkState_mem_enlargedBall (by norm_num) hk⟩

example (a : ℝ) (start : Lattice) (s t : ℝ≥0) (hst : s ≤ t)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (hz : z ∈ realizedRawExitEvent a start s) :
    z ∈ realizedRawExitEvent a start t :=
  realizedRawExitEvent_mono a start hst hz

end SquareIce.FullPlaneWalk.RawWalkFirstExitAudit
