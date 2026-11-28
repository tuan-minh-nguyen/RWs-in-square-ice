/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedPhysicalBracketVariation
import SquareIce.Probability.ObservedPhysicalCadlagClient

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Evaluated physical bracket variation and unfinished-holding client

On the genuine diagonal east-arrow observable with unit residual gaps and
amplitude scale two, the bracket is one from time one until the second arrival
and two at time two.  Consequently its exact variation is zero on `[1,3/2]`
and one on `[1,2]`.  Its occupied-bracket integral up to `3/2` is exactly
`1/2`, which isolates the unfinished second holding interval.  The second
compensated square is `4 - 2 = 2`, so the retained previous-process/mixed
algebra is not vacuous.  This deterministic quenched client is not the intended
stationary full-plane law and proves no convergence theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.Client
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

/-- The first-arrival normalized physical bracket is one. -/
theorem normalizedRealTimeBracket_diagonal_time_one :
    normalizedObservedNextChoiceRealTimeBracket 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 1 unitPhysicalSegment = 1 := by
  change (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
    diagonalArrowObservable 1 unitPhysicalSegment).2 = 1
  rw [normalizedRealTimeProfile_diagonal_time_one]

/-- Before the unfinished second arrival the normalized bracket remains one. -/
theorem normalizedRealTimeBracket_diagonal_time_three_halves :
    normalizedObservedNextChoiceRealTimeBracket 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable (3 / 2) unitPhysicalSegment = 1 := by
  change (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
    diagonalArrowObservable (3 / 2) unitPhysicalSegment).2 = 1
  rw [normalizedRealTimeProfile_diagonal_time_three_halves]

/-- The second genuine arrival makes the normalized physical bracket two. -/
theorem normalizedRealTimeBracket_diagonal_time_two :
    normalizedObservedNextChoiceRealTimeBracket 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 2 unitPhysicalSegment = 2 := by
  change (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
    diagonalArrowObservable 2 unitPhysicalSegment).2 = 2
  rw [normalizedRealTimeProfile_diagonal_time_two]

/-- There is no bracket variation between the first and second unit arrivals. -/
theorem eVariationOn_realTimeBracket_diagonal_one_to_three_halves :
    eVariationOn (fun t => normalizedObservedNextChoiceRealTimeBracket 2
        exitVisibilityDiagonalEnvironment diagonalArrowObservable t unitPhysicalSegment)
      (Set.univ ∩ Set.Icc 1 (3 / 2)) = 0 := by
  rw [eVariationOn_normalizedObservedNextChoiceRealTimeBracket 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment]
  rw [normalizedRealTimeBracket_diagonal_time_one,
    normalizedRealTimeBracket_diagonal_time_three_halves]
  norm_num

/-- The exact bracket variation across the second genuine arrival is one. -/
theorem eVariationOn_realTimeBracket_diagonal_one_to_two :
    eVariationOn (fun t => normalizedObservedNextChoiceRealTimeBracket 2
        exitVisibilityDiagonalEnvironment diagonalArrowObservable t unitPhysicalSegment)
      (Set.univ ∩ Set.Icc 1 2) = 1 := by
  rw [eVariationOn_normalizedObservedNextChoiceRealTimeBracket 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment]
  rw [normalizedRealTimeBracket_diagonal_time_one,
    normalizedRealTimeBracket_diagonal_time_two]
  norm_num

/-- The unfinished second holding interval does not alter the first-arrival
compensated square, which is zero at this unit-gap/scale-two test point. -/
theorem normalizedRealTimeCompensatedSquare_diagonal_time_three_halves :
    normalizedObservedNextChoiceRealTimeCompensatedSquare 2
      exitVisibilityDiagonalEnvironment diagonalArrowObservable (3 / 2)
      unitPhysicalSegment = 0 := by
  rw [normalizedObservedNextChoiceRealTimeCompensatedSquare_eq]
  change (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable (3 / 2) unitPhysicalSegment).1 ^ 2 -
    normalizedObservedNextChoiceRealTimeBracket 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable (3 / 2) unitPhysicalSegment = 0
  rw [normalizedRealTimeProfile_diagonal_time_three_halves,
    normalizedRealTimeBracket_diagonal_time_three_halves]
  norm_num

/-- At the second genuine arrival the compensated square is nonzero. -/
theorem normalizedRealTimeCompensatedSquare_diagonal_time_two :
    normalizedObservedNextChoiceRealTimeCompensatedSquare 2
      exitVisibilityDiagonalEnvironment diagonalArrowObservable 2
      unitPhysicalSegment = 2 := by
  rw [normalizedObservedNextChoiceRealTimeCompensatedSquare_eq]
  change (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 2 unitPhysicalSegment).1 ^ 2 -
    normalizedObservedNextChoiceRealTimeBracket 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 2 unitPhysicalSegment = 2
  rw [normalizedRealTimeProfile_diagonal_time_two,
    normalizedRealTimeBracket_diagonal_time_two]
  norm_num

/-- Literal count on the open second holding interval; the second arrival is
not inserted at `3/2`. -/
theorem observedFullArrivalCount_unitPhysicalSegment_three_halves :
    observedFullArrivalCount (3 / 2) unitPhysicalSegment = 1 := by
  apply ArrivalCount.arrivalNCard_eq_succ_iff observedFullGap unitPhysicalSegment
    goodPath_unitPhysicalSegment (3 / 2) 0 |>.2
  constructor
  · rw [show ArrivalCount.arrivalTime observedFullGap (0 + 1) unitPhysicalSegment =
      observedFullArrivalTime (0 + 1) unitPhysicalSegment from rfl,
      observedFullArrivalTime_unitPhysicalSegment]
    norm_num
  · rw [show ArrivalCount.arrivalTime observedFullGap (0 + 2) unitPhysicalSegment =
      observedFullArrivalTime (0 + 2) unitPhysicalSegment from rfl,
      observedFullArrivalTime_unitPhysicalSegment]
    norm_num

/-- The literal arrival count at the second unit arrival is two. -/
theorem observedFullArrivalCount_unitPhysicalSegment_two :
    observedFullArrivalCount 2 unitPhysicalSegment = 2 := by
  apply ArrivalCount.arrivalNCard_eq_succ_iff observedFullGap unitPhysicalSegment
    goodPath_unitPhysicalSegment 2 1 |>.2
  constructor
  · rw [show ArrivalCount.arrivalTime observedFullGap (1 + 1) unitPhysicalSegment =
      observedFullArrivalTime (1 + 1) unitPhysicalSegment from rfl,
      observedFullArrivalTime_unitPhysicalSegment]
    norm_num
  · rw [show ArrivalCount.arrivalTime observedFullGap (1 + 2) unitPhysicalSegment =
      observedFullArrivalTime (1 + 2) unitPhysicalSegment from rfl,
      observedFullArrivalTime_unitPhysicalSegment]
    norm_num

/-- The second arrival's explicit mixed/residual/bracket contribution is two.
Before it, the full raw process is `1/2`; the new raw innovation is also
`1/2`.  No previous-process cross term is discarded. -/
theorem normalizedSecondCompensatedSquareContribution_diagonal :
    2 * (2 * observedNextChoiceFullProcess exitVisibilityDiagonalEnvironment
        diagonalArrowObservable 1 unitPhysicalSegment) *
      (2 * observedNextChoiceFullInnovation exitVisibilityDiagonalEnvironment
        diagonalArrowObservable 1 unitPhysicalSegment) +
    (2 * observedNextChoiceFullInnovation exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 1 unitPhysicalSegment) ^ 2 -
    (2 : ℝ) ^ 2 * observedNextChoiceFullBracketIncrement
      exitVisibilityDiagonalEnvironment diagonalArrowObservable 1 unitPhysicalSegment = 2 := by
  norm_num [observedNextChoiceFullProcess, observedNextChoiceFullInnovation,
    observedNextChoiceFullBracketIncrement, rateTwoCenteredResidual,
    unitPhysicalSegment, observedNextChoiceValue_diagonalArrow]

/-- The arbitrary real-time compensated-square identity evaluates to the same
explicit second-arrival contribution, with literal counts one and two. -/
theorem normalizedRealTimeCompensatedSquare_diagonal_second_interval :
    normalizedObservedNextChoiceRealTimeCompensatedSquare 2
        exitVisibilityDiagonalEnvironment diagonalArrowObservable 2 unitPhysicalSegment -
      normalizedObservedNextChoiceRealTimeCompensatedSquare 2
        exitVisibilityDiagonalEnvironment diagonalArrowObservable (3 / 2)
        unitPhysicalSegment = 2 := by
  rw [normalizedObservedNextChoiceRealTimeCompensatedSquare_sub 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment (by norm_num : (3 / 2 : ℝ) ≤ 2),
    observedFullArrivalCount_unitPhysicalSegment_three_halves,
    observedFullArrivalCount_unitPhysicalSegment_two]
  simpa using normalizedSecondCompensatedSquareContribution_diagonal

/-- Exact time integral of the occupied physical bracket up to the middle of
the second gap.  The value `1/2` is precisely the unfinished holding term. -/
theorem intervalIntegral_realTimeBracket_diagonal_zero_to_three_halves :
    (∫ t in (0 : ℝ)..(3 / 2), normalizedObservedNextChoiceRealTimeBracket 2
      exitVisibilityDiagonalEnvironment diagonalArrowObservable t unitPhysicalSegment) =
      (1 / 2 : ℝ) := by
  rw [intervalIntegral_normalizedObservedNextChoiceRealTimeBracket 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment]
  rw [observedFullArrivalCount_unitPhysicalSegment_three_halves]
  norm_num [JumpClock.holdingTime, JumpClock.holdingStart,
    observedNextChoiceFullBracket, observedNextChoiceFullBracketIncrement,
    observedNextChoiceValue_diagonalArrow, ArrivalCount.arrivalTime,
    observedFullGap, unitPhysicalSegment]

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.BracketVariation.Client
