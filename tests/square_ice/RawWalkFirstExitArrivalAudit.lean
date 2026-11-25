import SquareIce.Probability.RawWalkFirstExitArrival

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk.RawWalkFirstExitArrivalClient

open InfiniteVolume
open SquareIce.FullPlaneWalk

#check @quenchedContinuousPath_firstExit_arrival
#print axioms quenchedContinuousPath_firstExit_arrival
#check @realizedRawExitEvent_arrival_iff_rawFirstExit
#print axioms realizedRawExitEvent_arrival_iff_rawFirstExit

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

/-- Non-vacuous arrival geometry at radius `1/2` and unit clock gaps: the first
arrival has index zero and its actual path value has the exact two-sided bound. -/
example (start : Lattice) (C : ℕ → Choice) :
    (1 / 2 : ℝ) ≤ dist (SquareIce.euclideanEmbed
        (quenchedContinuousPath start ((fun _ : ℕ => (1 : ℝ)), C)
          (arrivalTime (fun _ : ℕ => (1 : ℝ)) 0)))
      (SquareIce.euclideanEmbed start) ∧
    SquareIce.euclideanEmbed
        (quenchedContinuousPath start ((fun _ : ℕ => (1 : ℝ)), C)
          (arrivalTime (fun _ : ℕ => (1 : ℝ)) 0)) ∈
      Metric.ball (SquareIce.euclideanEmbed start) ((1 / 2 : ℝ) + 1) := by
  obtain ⟨n, hn, hout, hball, _⟩ :=
    quenchedContinuousPath_firstExit_arrival (a := (1 / 2 : ℝ))
      (start := start) (g := fun _ : ℕ => (1 : ℝ)) (by norm_num)
      goodRateTwoGaps_one (rawFirstExit_one_half start C)
  have hn0 : n = 0 := by omega
  subst n
  exact ⟨hout, hball⟩

/-- The same concrete exit is exactly the first realized-exit event along the
unit-gap arrival sequence. -/
example (start : Lattice) (C : ℕ → Choice) :
    ((fun _ : ℕ => (1 : ℝ)), C) ∈ realizedRawExitEvent (1 / 2) start
      (Real.toNNReal (arrivalTime (fun _ : ℕ => (1 : ℝ)) 0)) := by
  apply ((realizedRawExitEvent_arrival_iff_rawFirstExit (a := (1 / 2 : ℝ))
    (start := start) (g := fun _ : ℕ => (1 : ℝ)) (by norm_num)
    goodRateTwoGaps_one C 0).2 ?_).1
  simpa using rawFirstExit_one_half start C

end SquareIce.FullPlaneWalk.RawWalkFirstExitArrivalClient
