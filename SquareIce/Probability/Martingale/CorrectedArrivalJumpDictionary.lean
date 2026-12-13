import SquareIce.Probability.Stopping.RealTimeCountDeconditioning

/-! # Measurability of the arrival times of the realised clock -/

open MeasureTheory

namespace SquareIce.FullPlaneWalk.CorrectedArrivalJumpDictionary

open RealTimeCountDeconditioning

/-- Every realized clock arrival is globally measurable, with the regular
clock retained on the bad fibre. -/
theorem measurable_realizedJumpTime (k : ℕ) :
    Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).jumpTime k) := by
  classical
  have heq : (fun g : RateTwoClockSpace => (realizedJumpClock g).jumpTime k) =
      fun g => if GoodRateTwoGaps g then arrivalTime g k else (k : ℝ) + 1 := by
    funext g
    by_cases hg : GoodRateTwoGaps g
    · rw [if_pos hg, realizedJumpClock_of_good g hg]
      rfl
    · simp [realizedJumpClock, hg, JumpClock.regularClock]
  rw [heq]
  apply Measurable.ite measurableSet_goodRateTwoGaps
  · unfold arrivalTime
    fun_prop
  · fun_prop

end SquareIce.FullPlaneWalk.CorrectedArrivalJumpDictionary
