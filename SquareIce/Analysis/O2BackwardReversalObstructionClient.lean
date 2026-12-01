/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardReversalObstruction

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# A concrete nondegenerate backward-reversal obstruction

The unit-arrival clock and the real value sequence `0,1,1,...` give a direct
nonempty client of the general reversal obstruction.  This is a path-level
client, not a claim that this arbitrary sequence is a square-ice martingale.
-/

open Filter Function Set Topology
open scoped Topology

namespace SquareIce.FullPlaneWalk.O2BackwardReversalObstruction

/-- Positive unit arrival times form a nonexploding jump clock. -/
noncomputable def unitJumpClock : JumpClock where
  jumpTime n := (n : ℝ) + 1
  first_pos := by norm_num
  strictMono := by
    intro m n hmn
    dsimp
    have h : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, ?_⟩
    exact hn.trans (lt_add_of_pos_right _ zero_lt_one)

/-- One nondegenerate completed-arrival value jump. -/
def singleJumpResidualValue : ℕ → ℝ
  | 0 => 0
  | _ => 1

/-- The original unit-clock residual path really is càdlàg. -/
theorem isCadlagPath_unitResidual :
    JumpClock.IsCadlagPath (subordinatedPath unitJumpClock singleJumpResidualValue) := by
  exact isCadlagPath_subordinatedPath unitJumpClock singleJumpResidualValue

/-- The naïve reversal assigns the post-jump value one to its endpoint. -/
@[simp] theorem naive_unitReversal_zero :
    naiveFirstJumpValueReversal unitJumpClock singleJumpResidualValue 0 = 1 := by
  simp [singleJumpResidualValue]

/-- At reflected time one-half, naïve reversal instead gives the pre-jump
value zero. -/
@[simp] theorem naive_unitReversal_half :
    naiveFirstJumpValueReversal unitJumpClock singleJumpResidualValue (1 / 2 : ℝ) = 0 := by
  rw [naiveFirstJumpValueReversal_eq_preJump _ _ (by norm_num)]
  rfl

/-- Hence this explicit naïve reversal is not càdlàg. -/
theorem not_isCadlagPath_naive_unitReversal :
    ¬ JumpClock.IsCadlagPath
      (naiveFirstJumpValueReversal unitJumpClock singleJumpResidualValue) := by
  apply not_isCadlagPath_naiveFirstJumpValueReversal
  norm_num [singleJumpResidualValue]

/-- The original left-limit convention repairs the reflected endpoint in the
same explicit client. -/
theorem continuousWithinAt_leftLimit_unitReversal_zero :
    ContinuousWithinAt (leftLimitFirstJumpReversal unitJumpClock singleJumpResidualValue)
      (Set.Ioi 0) 0 := by
  exact continuousWithinAt_leftLimitFirstJumpReversal_zero
    unitJumpClock singleJumpResidualValue

/-- The repaired endpoint has the pre-jump value zero. -/
@[simp] theorem leftLimit_unitReversal_zero :
    leftLimitFirstJumpReversal unitJumpClock singleJumpResidualValue 0 = 0 := by
  simp [leftLimitFirstJumpReversal, singleJumpResidualValue]

/-- Away from the endpoint, the repaired client is the original value
reversal; in particular its value at one-half is zero. -/
@[simp] theorem leftLimit_unitReversal_half :
    leftLimitFirstJumpReversal unitJumpClock singleJumpResidualValue (1 / 2 : ℝ) = 0 := by
  rw [leftLimitFirstJumpReversal_eq_naive_of_ne_zero _ _ (by norm_num)]
  exact naive_unitReversal_half

end SquareIce.FullPlaneWalk.O2BackwardReversalObstruction
