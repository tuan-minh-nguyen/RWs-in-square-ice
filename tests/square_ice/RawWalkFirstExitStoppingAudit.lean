import SquareIce.Probability.RawWalkFirstExitStopping

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk.RawWalkFirstExitStoppingClient

open InfiniteVolume InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk

#check @isStoppingTime_rawFirstExit_natural
#print axioms SquareIce.FullPlaneWalk.isStoppingTime_rawFirstExit_natural
#check @isStoppingTime_rawFirstExit_correctedSkeleton
#print axioms SquareIce.FullPlaneWalk.isStoppingTime_rawFirstExit_correctedSkeleton

/-- Every unit-step path supplies the finite exit used by the concrete clients. -/
private lemma rawFirstExit_one_half (start : Lattice) (C : ℕ → Choice) :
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

/-- The new optional-time theorem sees the concrete exit fibre, and the previous
arrival dictionary evaluates that same exit on the actual unit-gap clock. -/
example (start : Lattice) (C : ℕ → Choice) :
    MeasurableSet[tiledSkeletonFiltration start 1]
      {D : ℕ → Choice | rawFirstExit (1 / 2) start D = ((1 : ℕ) : WithTop ℕ)} ∧
    ((fun _ : ℕ => (1 : ℝ)), C) ∈ realizedRawExitEvent (1 / 2) start
      (Real.toNNReal (arrivalTime (fun _ : ℕ => (1 : ℝ)) 0)) := by
  constructor
  · exact (isStoppingTime_rawFirstExit_natural (1 / 2) start).measurableSet_eq_of_countable 1
  · apply ((realizedRawExitEvent_arrival_iff_rawFirstExit (a := (1 / 2 : ℝ))
      (start := start) (g := fun _ : ℕ => (1 : ℝ)) (by norm_num)
      goodRateTwoGaps_one C 0).2 ?_).1
    simpa using rawFirstExit_one_half start C

/-- The completed-choice version also sees the same one-step exit fibre. -/
example (start : Lattice) :
    MeasurableSet[correctedSkeletonFiltration 1]
      {D : ℕ → Choice | rawFirstExit (1 / 2) start D = ((1 : ℕ) : WithTop ℕ)} :=
  (isStoppingTime_rawFirstExit_correctedSkeleton
    (1 / 2) start).measurableSet_eq_of_countable 1

end SquareIce.FullPlaneWalk.RawWalkFirstExitStoppingClient
