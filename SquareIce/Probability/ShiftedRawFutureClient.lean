/-
A concrete residual-path client for `ShiftedRawFuture`.

The split has two completed choices.  A unit-gap clock makes the first two
residual jumps occur exactly one and two residual time units later.  The client
checks that they use `C 2`, then `C 3`, not a freshly restarted `C 0`.
-/
import SquareIce.Probability.ShiftedRawFuture

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ShiftedRawFuture.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ShiftedRawFuture
open SquareIce.FullPlaneWalk.QuenchedRawRelativeFuture
open SquareIce.FixedTimePoisson

private def unitClock : RateTwoClockSpace := fun _ ↦ 1

private lemma goodPath_unitClock : ArrivalCount.GoodPath canonicalGap unitClock := by
  exact ClockBridge.goodPathOfGoodRateTwoGaps unitClock goodRateTwoGaps_one

private lemma count_unitClock_zero : count canonicalGap 0 unitClock = 0 := by
  exact ArrivalCount.arrivalNCardNN_zero canonicalGap unitClock goodPath_unitClock

private lemma count_unitClock_one : count canonicalGap 1 unitClock = 1 := by
  apply ArrivalCount.arrivalNCardNN_of_gap canonicalGap unitClock goodPath_unitClock 1 1
  norm_num [ArrivalCount.arrivalTime, canonicalGap, unitClock]

private lemma count_unitClock_two : count canonicalGap 2 unitClock = 2 := by
  apply ArrivalCount.arrivalNCardNN_of_gap canonicalGap unitClock goodPath_unitClock 2 2
  norm_num [ArrivalCount.arrivalTime, canonicalGap, unitClock]

private lemma residualTime_one :
    (3 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0) = 1 := by
  apply NNReal.eq
  rw [NNReal.coe_sub (by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num))]
  norm_num

private lemma residualTime_two :
    (5 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0) = 2 := by
  apply NNReal.eq
  rw [NNReal.coe_sub (by exact_mod_cast (show (1 : ℝ) / 2 ≤ 5 / 2 by norm_num))]
  norm_num

/-- At the residual base time the suffix path is zero. -/
theorem rawRelativeFutureOfSuffix_unitClock_base (C : ℕ → Choice) :
    rawRelativeFutureOfSuffix (1 / 2 : ℝ≥0) (unitClock, choiceSuffix 2 C)
      ⟨1 / 2, by simp⟩ = 0 := by
  change displacement 0 (choiceSuffix 2 C)
    (count canonicalGap ((1 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0)) unitClock) = 0
  simp [count_unitClock_zero, displacement_zero]

/-- With two choices already completed, the first future jump is exactly the
 original choice `C 2`. -/
theorem rawRelativeFutureOfFull_unitClock_offsetTwo_firstJump
    (start : Lattice) (C : ℕ → Choice) :
    rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 2 start (unitClock, C)
      ⟨3 / 2, by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num)⟩ =
        spatialJump (C 2) := by
  rw [rawRelativeFutureOfFull_eq_rawRelativeFutureOfSuffix]
  change displacement 0 (choiceSuffix 2 C)
    (count canonicalGap ((3 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0)) unitClock) = _
  rw [residualTime_one, count_unitClock_one]
  simp [displacement_succ, displacement_zero]

/-- The same whole-path reconstruction gives the next two original choices,
 with no reindexing or fresh restart. -/
theorem rawRelativeFutureOfFull_unitClock_offsetTwo_secondJump
    (start : Lattice) (C : ℕ → Choice) :
    rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 2 start (unitClock, C)
      ⟨5 / 2, by exact_mod_cast (show (1 : ℝ) / 2 ≤ 5 / 2 by norm_num)⟩ =
        spatialJump (C 2) + spatialJump (C 3) := by
  rw [rawRelativeFutureOfFull_eq_rawRelativeFutureOfSuffix]
  change displacement 0 (choiceSuffix 2 C)
    (count canonicalGap ((5 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0)) unitClock) = _
  rw [residualTime_two, count_unitClock_two]
  simp [displacement_succ, displacement_zero, choiceSuffix]

/-- Arbitrarily changing only the completed prefix cannot change any residual
 path value.  This is a pathwise statement, not an independence assertion. -/
theorem rawRelativeFutureOfFull_congr_of_suffix
    (s : ℝ≥0) (k : ℕ) (start : Lattice) (U : ℕ → ℝ) (C D : ℕ → Choice)
    (h : ∀ i, C (k + i) = D (k + i)) :
    rawRelativeFutureOfFull s k start (U, C) =
      rawRelativeFutureOfFull s k start (U, D) := by
  rw [rawRelativeFutureOfFull_eq_rawRelativeFutureOfSuffix,
    rawRelativeFutureOfFull_eq_rawRelativeFutureOfSuffix]
  have hs : choiceSuffix k C = choiceSuffix k D := by
    funext i
    exact h i
  rw [hs]

/-- The first residual step remains a genuine unit lattice jump after the
 nonzero split. -/
theorem sqNorm_rawRelativeFutureOfFull_unitClock_offsetTwo_firstJump
    (start : Lattice) (C : ℕ → Choice) :
    sqNorm (rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 2 start (unitClock, C)
      ⟨3 / 2, by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num)⟩) = 1 := by
  rw [rawRelativeFutureOfFull_unitClock_offsetTwo_firstJump]
  exact sqNorm_spatialJump (C 2)

end

end SquareIce.FullPlaneWalk.ShiftedRawFuture.Client
