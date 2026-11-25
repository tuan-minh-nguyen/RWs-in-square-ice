import SquareIce.Probability.RawWalkFirstExitRealTime

open Function MeasureTheory Preorder Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk.RawWalkFirstExitRealTimeClient

open InfiniteVolume InfiniteVolume.StationaryCellTrial
open RealTimeCountDeconditioning RealTimeStrongMarkov ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk

#check @measurableSet_realizedRawExitEvent_preStopping
#print axioms SquareIce.FullPlaneWalk.measurableSet_realizedRawExitEvent_preStopping
#check @rawFirstExitRealTime
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime
#check @rawFirstExitRealTime_of_top
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime_of_top
#check @rawFirstExitRealTime_of_zero
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime_of_zero
#check @rawFirstExitRealTime_of_succ
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime_of_succ
#check @rawFirstExitRealTime_of_good_succ
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime_of_good_succ
#check @rawFirstExitRealTime_le_iff_mem_realizedRawExitEvent
#print axioms SquareIce.FullPlaneWalk.rawFirstExitRealTime_le_iff_mem_realizedRawExitEvent
#check @measurableSet_rawFirstExitRealTime_le_preStopping
#print axioms SquareIce.FullPlaneWalk.measurableSet_rawFirstExitRealTime_le_preStopping
#check @rawRealTimePreStoppingFiltration
#print axioms SquareIce.FullPlaneWalk.rawRealTimePreStoppingFiltration
#check @isStoppingTime_rawFirstExitRealTime
#print axioms SquareIce.FullPlaneWalk.isStoppingTime_rawFirstExitRealTime
#check @isStoppingTime_rawFirstExitRealTime_min_const
#print axioms SquareIce.FullPlaneWalk.isStoppingTime_rawFirstExitRealTime_min_const
#check @stoppedValue_quenchedContinuousPath_rawFirstExitRealTime_of_succ
#print axioms SquareIce.FullPlaneWalk.stoppedValue_quenchedContinuousPath_rawFirstExitRealTime_of_succ
#check @stoppedValue_quenchedContinuousPath_rawFirstExitRealTime_mem
#print axioms SquareIce.FullPlaneWalk.stoppedValue_quenchedContinuousPath_rawFirstExitRealTime_mem

/-- Every unit-step path has skeleton first exit one at radius one half. -/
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

/-- The good unit-gap clock realizes the first spatial exit at real time one. -/
theorem unitClock_rawFirstExitRealTime_one_half (start : Lattice) (C : ℕ → Choice) :
    rawFirstExitRealTime (1 / 2) start ((fun _ : ℕ => (1 : ℝ)), C) =
      ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  rw [rawFirstExitRealTime_of_good_succ (1 / 2) start
    ((fun _ : ℕ => (1 : ℝ)), C) 0 goodRateTwoGaps_one
    (by simpa using rawFirstExit_one_half start C)]
  norm_num [arrivalTime]
#check @unitClock_rawFirstExitRealTime_one_half
#print axioms SquareIce.FullPlaneWalk.RawWalkFirstExitRealTimeClient.unitClock_rawFirstExitRealTime_one_half

private lemma notGoodRateTwoGaps_zero : ¬ GoodRateTwoGaps (fun _ : ℕ => (0 : ℝ)) := by
  intro hg
  linarith [hg.positive 0]

/-- The same computation on non-good zero gaps uses the genuine regular
fallback rather than silently treating those gaps as an exponential clock. -/
theorem zeroClock_rawFirstExitRealTime_one_half_fallback
    (start : Lattice) (C : ℕ → Choice) :
    rawFirstExitRealTime (1 / 2) start ((fun _ : ℕ => (0 : ℝ)), C) =
      ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  rw [rawFirstExitRealTime_of_succ (1 / 2) start
    ((fun _ : ℕ => (0 : ℝ)), C) 0 (by simpa using rawFirstExit_one_half start C)]
  norm_num [realizedJumpClock, notGoodRateTwoGaps_zero, JumpClock.regularClock]
#check @zeroClock_rawFirstExitRealTime_one_half_fallback
#print axioms SquareIce.FullPlaneWalk.RawWalkFirstExitRealTimeClient.zeroClock_rawFirstExitRealTime_one_half_fallback

/-- The new stopped path, not merely its time, crosses the threshold and keeps
the exact unit overshoot bound on a concrete nonconstant walk state. -/
theorem unitClock_stoppedFirstExit_geometry (start : Lattice) (C : ℕ → Choice) :
    (1 / 2 : ℝ) ≤ dist (SquareIce.euclideanEmbed
      (stoppedValue (fun (t : ℝ≥0) z => quenchedContinuousPath start z (t : ℝ))
        (rawFirstExitRealTime (1 / 2) start) ((fun _ : ℕ => (1 : ℝ)), C)))
      (SquareIce.euclideanEmbed start) ∧
    SquareIce.euclideanEmbed
      (stoppedValue (fun (t : ℝ≥0) z => quenchedContinuousPath start z (t : ℝ))
        (rawFirstExitRealTime (1 / 2) start) ((fun _ : ℕ => (1 : ℝ)), C)) ∈
      Metric.ball (SquareIce.euclideanEmbed start) ((1 / 2 : ℝ) + 1) := by
  obtain ⟨n, hn, hout, hball⟩ :=
    stoppedValue_quenchedContinuousPath_rawFirstExitRealTime_mem
      (a := (1 / 2 : ℝ)) (by norm_num) start ((fun _ : ℕ => (1 : ℝ)), C)
      (k := (1 : ℕ)) (rawFirstExit_one_half start C)
  exact ⟨hout, hball⟩
#check @unitClock_stoppedFirstExit_geometry
#print axioms SquareIce.FullPlaneWalk.RawWalkFirstExitRealTimeClient.unitClock_stoppedFirstExit_geometry

/-- The optional-time theorem indeed supplies the concrete bounded fibre in
the newly constructed joint pre-stopping filtration. -/
example (start : Lattice) :
    MeasurableSet[rawRealTimePreStoppingFiltration 1]
      {z : QuenchedSpace | rawFirstExitRealTime (1 / 2) start z ≤
        ((1 : ℝ≥0) : WithTop ℝ≥0)} :=
  isStoppingTime_rawFirstExitRealTime (by norm_num) start 1

end SquareIce.FullPlaneWalk.RawWalkFirstExitRealTimeClient
