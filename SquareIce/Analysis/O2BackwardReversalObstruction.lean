/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ExactArrivalCount

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# The left-limit convention is necessary for backward time reversal

The forward maximal argument uses càdlàg paths.  This module records a
path-level obstruction to transporting that argument by naively reversing the
values of a subordinated jump path.  At the first jump, value reversal assigns
the post-jump value at the reflected endpoint and the pre-jump value
immediately to its right.  Hence it is not right-continuous whenever those
values differ.  The left-limit endpoint convention used by the manuscript
repairs exactly this defect.

This is a deterministic obstruction on the same `JumpClock` subordination
interface used by the physical real-time profiles.  It is not a backward
martingale, reversed-law, or maximal-moment theorem.
-/

open Filter Function Set Topology
open scoped Topology

namespace SquareIce.FullPlaneWalk.O2BackwardReversalObstruction

universe u

/-- A sequence of completed-arrival residual values subordinated to a jump
clock.  No martingale assertion is made about the arbitrary value sequence. -/
noncomputable def subordinatedPath {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) (t : ℝ) : E :=
  A (c.count t)

/-- Value reversal about the first jump, without taking the original left
limit.  The reflected endpoint is time zero. -/
noncomputable def naiveFirstJumpValueReversal {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) (s : ℝ) : E :=
  subordinatedPath c A (c.jumpTime 0 - s)

/-- The first-jump endpoint repaired by the original left limit.  Away from
that endpoint no values are changed. -/
noncomputable def leftLimitFirstJumpReversal {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) (s : ℝ) : E :=
  if s = 0 then A 0 else naiveFirstJumpValueReversal c A s

/-- The original subordinated path has the càdlàg regularity used by the
forward argument. -/
theorem isCadlagPath_subordinatedPath {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) :
    JumpClock.IsCadlagPath (subordinatedPath c A) := by
  exact c.isCadlagPath_subordinate A

/-- The naïve reflected endpoint is the post-jump value. -/
@[simp] theorem naiveFirstJumpValueReversal_zero {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) :
    naiveFirstJumpValueReversal c A 0 = A 1 := by
  simp [naiveFirstJumpValueReversal, subordinatedPath]

/-- Immediately to the right of the reflected endpoint, naïve reversal
returns the pre-jump value. -/
theorem naiveFirstJumpValueReversal_eq_preJump {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) {s : ℝ} (hs : 0 < s) :
    naiveFirstJumpValueReversal c A s = A 0 := by
  unfold naiveFirstJumpValueReversal subordinatedPath
  rw [(c.count_eq_zero_iff _).2 (sub_lt_self _ hs)]

/-- Naïve value reversal destroys right-continuity at a nondegenerate first
jump.  Thus forward càdlàg regularity alone cannot justify this reversal. -/
theorem not_continuousWithinAt_naiveFirstJumpValueReversal
    {E : Type u} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) (hA : A 0 ≠ A 1) :
    ¬ ContinuousWithinAt (naiveFirstJumpValueReversal c A) (Set.Ioi 0) 0 := by
  intro hright
  have hpost : Tendsto (naiveFirstJumpValueReversal c A) (𝓝[>] 0) (𝓝 (A 1)) := by
    simpa only [ContinuousWithinAt, naiveFirstJumpValueReversal_zero] using hright
  have hpre : Tendsto (naiveFirstJumpValueReversal c A) (𝓝[>] 0) (𝓝 (A 0)) := by
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c.first_pos)] with s hs _hsT
    exact naiveFirstJumpValueReversal_eq_preJump c A hs
  exact hA (tendsto_nhds_unique hpre hpost)

/-- Consequently the naïve value-reversed path is not càdlàg at all: its
required right-continuity fails at the reflected first jump. -/
theorem not_isCadlagPath_naiveFirstJumpValueReversal
    {E : Type u} [TopologicalSpace E] [T2Space E]
    (c : JumpClock) (A : ℕ → E) (hA : A 0 ≠ A 1) :
    ¬ JumpClock.IsCadlagPath (naiveFirstJumpValueReversal c A) := by
  intro hcadlag
  exact not_continuousWithinAt_naiveFirstJumpValueReversal c A hA (hcadlag.1 0)

/-- The left-limit endpoint convention restores right-continuity at the
reflected first jump, with no hypothesis on the value sequence. -/
theorem continuousWithinAt_leftLimitFirstJumpReversal_zero
    {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) :
    ContinuousWithinAt (leftLimitFirstJumpReversal c A) (Set.Ioi 0) 0 := by
  have heq : leftLimitFirstJumpReversal c A =ᶠ[𝓝[>] 0] fun _ => A 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c.first_pos)] with s hs _hsT
    rw [leftLimitFirstJumpReversal, if_neg (ne_of_gt hs)]
    exact naiveFirstJumpValueReversal_eq_preJump c A hs
  have hconst : Tendsto (fun _ : ℝ => A 0) (𝓝[>] 0)
      (𝓝 (leftLimitFirstJumpReversal c A 0)) := by
    simpa only [leftLimitFirstJumpReversal, ↓reduceIte] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => A 0) (𝓝[>] 0) (𝓝 (A 0)))
  exact (tendsto_congr' heq).2 hconst

/-- The repaired and naïve paths differ only at the reflected jump endpoint. -/
theorem leftLimitFirstJumpReversal_eq_naive_of_ne_zero
    {E : Type u} [TopologicalSpace E]
    (c : JumpClock) (A : ℕ → E) {s : ℝ} (hs : s ≠ 0) :
    leftLimitFirstJumpReversal c A s = naiveFirstJumpValueReversal c A s := by
  simp [leftLimitFirstJumpReversal, hs]

end SquareIce.FullPlaneWalk.O2BackwardReversalObstruction
