/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.JoinedCell.ShiftedMomentSobolev

/-!
# Vertex-moment form of the joined shifted-power recursion

The lower-exponent source budget in `ShiftedMomentSobolev.lean` is a sum
of two endpoint values over every positive cell bond.  We first sum those
same contributions by joined vertex.  The native degree/mass estimate then
bounds the bond budget by eight times the corresponding joined vertex moment.
No edge is discarded, and doubled boundary masses and both cell copies remain
visible in the exact endpoint/degree identity.

Substituting this comparison at exponent `n + 1` turns the successor
estimate into a recursion from the vertex moment of order `2 * n` to the
shifted-power defect and moment of order `2 * (n + 1)`.  The predecessor
Dirichlet energy and the exact lower-power and baseline terms are retained.
The source equation, its bond field, the positive shift and zero-boundary
hypothesis are unchanged.  This is a fixed-cell vertex-moment step, not a
statistical source estimate or a completed Moser iteration.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Both lower-power endpoint values, over both copies of every cell bond,
can be summed instead against the actual joined conductance degree.  This is
an equality of finite sums, not an equal-degree or unit-weight assertion. -/
theorem bondShiftLowerMoment_eq_degreeMoment
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    bondShiftLowerMoment U n b f =
      ∑ x, conductanceDegree (joinedConductance U) x *
        (shift b (f x) ^ (n - 1)) ^ 2 := by
  classical
  unfold bondShiftLowerMoment
  simp_rw [joinedDegree_endpointIncidence, Finset.sum_mul]
  rw [Finset.sum_comm]
  symm
  apply Finset.sum_congr rfl
  intro z _
  calc
    (∑ x, (edgeWeight U z.2 *
        ((if x = copyVertex U z.1 (leftEndpoint U z.2) then (1 : ℝ) else 0) +
          (if x = copyVertex U z.1 (rightEndpoint U z.2) then (1 : ℝ) else 0))) *
          (shift b (f x) ^ (n - 1)) ^ 2) =
        edgeWeight U z.2 *
          ((shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2 +
            (shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1)) ^ 2) := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      apply congrArg (fun t : ℝ => edgeWeight U z.2 * t)
      simp_rw [add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_add_distrib]
      simp
    _ = edgeWeight U z.2 *
        ((shift b (f (copyVertex U z.1 (rightEndpoint U z.2))) ^ (n - 1)) ^ 2 +
          (shift b (f (copyVertex U z.1 (leftEndpoint U z.2))) ^ (n - 1)) ^ 2) := by
      ring

/-- The lower-exponent bond moment is at most eight times the literal joined
vertex moment of order `2 * (n - 1)`.  Squaring makes every endpoint value
nonnegative even when `n - 1` is odd; natural subtraction at `n = 0` is kept. -/
theorem bondShiftLowerMoment_le_eight_joinedShiftPowerMoment
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    bondShiftLowerMoment U n b f ≤
      8 * joinedShiftPowerMoment U (2 * (n - 1)) b f := by
  rw [bondShiftLowerMoment_eq_degreeMoment]
  calc
    (∑ x, conductanceDegree (joinedConductance U) x *
        (shift b (f x) ^ (n - 1)) ^ 2) ≤
        ∑ x, (8 * joinedWeight U x) * (shift b (f x) ^ (n - 1)) ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_right (joinedDegree_le_eight_mul_weight U x)
        (sq_nonneg _)
    _ = 8 * joinedShiftPowerMoment U (2 * (n - 1)) b f := by
      rw [joinedShiftPowerMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [show 2 * (n - 1) = (n - 1) * 2 by omega, pow_mul]
      ring

/-- Defect-retaining vertex-moment successor step.  The source-controlled
bond moment is controlled by the preceding joined vertex
moment `M_(2*n)`.  The predecessor half-power Dirichlet energy remains on the
left with its original coefficient. -/
theorem orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le_vertexMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B)
    (hf : JoinedZeroBoundary U f) :
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect (n + 1) b (f x)) +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      64 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        joinedShiftPowerMoment U (2 * n) b f := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le
    U n hb f B hB hqjoin hf
  have hv : bondShiftLowerMoment U (n + 1) b f ≤
      8 * joinedShiftPowerMoment U (2 * n) b f := by
    simpa only [Nat.add_sub_cancel] using
      bondShiftLowerMoment_le_eight_joinedShiftPowerMoment U (n + 1) b f
  have hmul := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 by positivity)
  calc
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect (n + 1) b (f x)) +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
        8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := h
    _ ≤ 8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          (8 * joinedShiftPowerMoment U (2 * n) b f) := hmul
    _ = 64 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        joinedShiftPowerMoment U (2 * n) b f := by ring

/-- Direct vertex-moment recursion at orders `2 * n` and `2 * (n + 1)`.
It retains the exact mixed lower-power term, the baseline term with total
mass `2 * area U`, and the predecessor energy defect.  In particular, the
right-hand source budget no longer requires a separate bond-moment estimate. -/
theorem joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B)
    (hf : JoinedZeroBoundary U f) :
    joinedShiftPowerMoment U (2 * (n + 1)) b f +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      2 * b ^ (n + 1) * joinedShiftPowerMoment U (n + 1) b f -
        2 * area U * b ^ (2 * (n + 1)) +
        64 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          joinedShiftPowerMoment U (2 * n) b f := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le_vertexMoment
    U n hb f B hB hqjoin hf
  rw [orderedVertexMoment_joined_shiftPowerDefect_eq] at h
  linarith

end

end SquareIce.CellGrid.Rect
