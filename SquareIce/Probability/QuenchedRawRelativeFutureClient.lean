/-
A concrete nonzero residual-jump check for `QuenchedRawRelativeFuture`.
The constant unit-gap clock is good.  One time unit after the residual start,
the reconstructed relative walk has made exactly its first original skeleton
step.  This is a deterministic client, not a probability estimate.
-/
import SquareIce.Probability.QuenchedRawRelativeFuture

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedRawRelativeFuture.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.PostStraddleCount

private def unitClock : RateTwoClockSpace := fun _ ↦ 1

private lemma goodPath_unitClock : ArrivalCount.GoodPath canonicalGap unitClock := by
  exact ClockBridge.goodPathOfGoodRateTwoGaps unitClock goodRateTwoGaps_one

private lemma count_unitClock_zero : count canonicalGap 0 unitClock = 0 := by
  exact ArrivalCount.arrivalNCardNN_zero canonicalGap unitClock goodPath_unitClock

private lemma count_unitClock_one : count canonicalGap 1 unitClock = 1 := by
  apply ArrivalCount.arrivalNCardNN_of_gap canonicalGap unitClock goodPath_unitClock 1 1
  norm_num [ArrivalCount.arrivalTime, canonicalGap, unitClock]

/-- At residual time zero the reconstructed relative path is anchored at zero. -/
theorem rawRelativeFutureOfFull_unitClock_base (start : Lattice) (C : ℕ → Choice) :
    rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 0 start (unitClock, C) ⟨1 / 2, by simp⟩ = 0 := by
  simp [rawRelativeFutureOfFull, count_unitClock_zero, displacement_zero]

/-- After one residual time unit, the actual reconstructed relative path is the
first original spatial choice, with no replacement by a fresh or symmetrized
walker. -/
theorem rawRelativeFutureOfFull_unitClock_firstJump (start : Lattice) (C : ℕ → Choice) :
    rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 0 start (unitClock, C)
      ⟨3 / 2, by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num)⟩ = spatialJump (C 0) := by
  have htime : (3 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num))]
    norm_num
  change displacement start C (0 + count canonicalGap
      ((3 / 2 : ℝ≥0) - (1 / 2 : ℝ≥0)) unitClock) - displacement start C 0 =
    spatialJump (C 0)
  rw [htime, count_unitClock_one]
  simp [displacement_succ]

/-- The nonzero spatial content of the first reconstructed future jump. -/
theorem sqNorm_rawRelativeFutureOfFull_unitClock_firstJump
    (start : Lattice) (C : ℕ → Choice) :
    sqNorm (rawRelativeFutureOfFull (1 / 2 : ℝ≥0) 0 start (unitClock, C)
      ⟨3 / 2, by exact_mod_cast (show (1 : ℝ) / 2 ≤ 3 / 2 by norm_num)⟩) = 1 := by
  rw [rawRelativeFutureOfFull_unitClock_firstJump]
  exact sqNorm_spatialJump (C 0)

end

end SquareIce.FullPlaneWalk.QuenchedRawRelativeFuture.Client
