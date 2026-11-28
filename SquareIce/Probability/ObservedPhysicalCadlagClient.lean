/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedPhysicalCadlag
import SquareIce.Probability.CorrectedNaturalPrefixLoss

set_option maxHeartbeats 1000000
set_option autoImplicit false

/-!
# Nonzero physical next-choice càdlàg client

The local east-arrow observable is nonconstant as an environment observable.
On the deterministic diagonal environment its actual outgoing-kernel image is
one.  A unit-gap common observation therefore evaluates to `(1,1)` after the
first residual arrival and `(2,2)` after the second, at amplitude scale two.
The intermediate real time `3/2` retains the completed first arrival and does
not invent the unfinished second one.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

/-- The deterministic diagonal environment is translation invariant. -/
lemma translate_exitVisibilityDiagonalEnvironment (z : Lattice) :
    translate z exitVisibilityDiagonalEnvironment = exitVisibilityDiagonalEnvironment := by
  ext x <;>
    simp [SquareIce.translate, exitVisibilityDiagonalEnvironment,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight]

/-- The real outgoing-kernel image of the nonconstant east-arrow observable is
exactly one on the diagonal environment. -/
theorem observedNextChoiceValue_diagonalArrow (x : Lattice) :
    observedNextChoiceValue exitVisibilityDiagonalEnvironment
      diagonalArrowObservable x = 1 := by
  have hsum : (∑ c : Choice,
      (((currentRate exitVisibilityDiagonalEnvironment 0 c / 2 : ℝ) : ℂ))) = 1 := by
    exact_mod_cast currentRate_half_sum exitVisibilityDiagonalEnvironment 0
  unfold observedNextChoiceValue uniformizedObservable
  simp only [translate_exitVisibilityDiagonalEnvironment,
    diagonalArrowObservable_diagonal, mul_one]
  rw [hsum]
  norm_num

/-- The canonical physical coefficient is nonzero, not an inserted unit test
function. -/
theorem observedNextChoiceValue_diagonalArrow_ne_zero (x : Lattice) :
    observedNextChoiceValue exitVisibilityDiagonalEnvironment
      diagonalArrowObservable x ≠ 0 := by
  rw [observedNextChoiceValue_diagonalArrow]
  norm_num

/-- A common full observation with unit residual gaps and arbitrary fixed
spatial labels.  The diagonal environment makes the labels immaterial to the
coefficient, while the theorem in the source retains the genuine trajectory. -/
def unitPhysicalSegment : ObservedFullSegment :=
  ((fun _ ↦ (1 : ℝ)), fun _ ↦ (0 : Lattice))

/-- The unit-gap observation is positive and nonexploding. -/
theorem goodPath_unitPhysicalSegment :
    ArrivalCount.GoodPath observedFullGap unitPhysicalSegment := by
  apply goodPath_observedFullSegment_of_clock
  exact ClockBridge.goodPathOfGoodRateTwoGaps (fun _ ↦ (1 : ℝ)) goodRateTwoGaps_one

/-- Every positive-indexed unit-clock arrival has its literal integer time. -/
theorem observedFullArrivalTime_unitPhysicalSegment (n : ℕ) :
    observedFullArrivalTime (n + 1) unitPhysicalSegment = (n + 1 : ℝ) := by
  simp [observedFullArrivalTime, ArrivalCount.arrivalTime,
    observedFullGap, unitPhysicalSegment]

/-- The first arrival gives nonzero normalized physical process and bracket. -/
theorem normalizedRealTimeProfile_diagonal_time_one :
    normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 1 unitPhysicalSegment = (1, 1) := by
  have ht : (1 : ℝ) = observedFullArrivalTime (0 + 1) unitPhysicalSegment := by
    rw [observedFullArrivalTime_unitPhysicalSegment]
    norm_num
  have h := normalizedObservedNextChoiceRealTimeProfile_arrivalTime 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment 0
  rw [← ht] at h
  rw [h]
  norm_num [normalizedObservedNextChoiceFullProfile,
    observedNextChoiceFullInnovation, observedNextChoiceFullBracketIncrement,
    rateTwoCenteredResidual, unitPhysicalSegment, observedNextChoiceValue_diagonalArrow]

/-- Between the first and second arrivals no unfinished second arrival is
inserted: the profile remains the completed first-arrival value. -/
theorem normalizedRealTimeProfile_diagonal_time_three_halves :
    normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable (3 / 2) unitPhysicalSegment = (1, 1) := by
  have hc : observedFullArrivalCount (3 / 2) unitPhysicalSegment = 1 := by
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
  unfold normalizedObservedNextChoiceRealTimeProfile
  rw [hc]
  norm_num [normalizedObservedNextChoiceFullProfile,
    observedNextChoiceFullInnovation, observedNextChoiceFullBracketIncrement,
    rateTwoCenteredResidual, unitPhysicalSegment, observedNextChoiceValue_diagonalArrow]

/-- The second genuine residual arrival changes both normalized coordinates;
the common real-time assembly is not frozen at its first value. -/
theorem normalizedRealTimeProfile_diagonal_time_two :
    normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 2 unitPhysicalSegment = (2, 2) := by
  have ht : (2 : ℝ) = observedFullArrivalTime (1 + 1) unitPhysicalSegment := by
    rw [observedFullArrivalTime_unitPhysicalSegment]
    norm_num
  have h := normalizedObservedNextChoiceRealTimeProfile_arrivalTime 2
    exitVisibilityDiagonalEnvironment diagonalArrowObservable unitPhysicalSegment
    goodPath_unitPhysicalSegment 1
  rw [← ht] at h
  rw [h]
  norm_num [normalizedObservedNextChoiceFullProfile,
    observedNextChoiceFullInnovation, observedNextChoiceFullBracketIncrement,
    rateTwoCenteredResidual, unitPhysicalSegment, observedNextChoiceValue_diagonalArrow]

/-- The evaluated second physical bracket is strictly positive. -/
theorem normalizedRealTimeBracket_diagonal_time_two_pos :
    0 < (normalizedObservedNextChoiceRealTimeProfile 2 exitVisibilityDiagonalEnvironment
      diagonalArrowObservable 2 unitPhysicalSegment).2 := by
  rw [normalizedRealTimeProfile_diagonal_time_two]
  norm_num

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PhysicalCadlag.Client
