/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedDirichletPoincare
import SquareIce.Analysis.CellJoinedEnergyRecurrence

/-!
# Exponent-doubling shifted moments on the joined finite cell

For a field vanishing on the common boundary, the shifted-power defect
`shift b f ^ n - b ^ n` also vanishes there and has exactly the same Dirichlet
energy as `shift b f ^ n`.  Thus the native zero-boundary Poincare inequality
applies without imposing the impossible positive-shift boundary condition.
Combining it with the existing source-absorption estimate controls the defect
moment of order `2 * n` by the lower-exponent bond moment.

A successor form retains the preceding half-power energy as an explicit
nonnegative defect.  These are fixed-cell weighted Sobolev/Moser ingredients,
not a uniform iteration, statistical source estimate or physical response law.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- The shifted-power defect vanishes whenever the original field is
nonpositive, and has the same increments as the shifted power itself. -/
def shiftPowerDefect (n : ℕ) (b t : ℝ) : ℝ := shift b t ^ n - b ^ n

/-- The literal joined-weight moment of a natural-power shifted field. -/
def joinedShiftPowerMoment (U : Rect) (q : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ x, joinedWeight U x * shift b (f x) ^ q

/-- Zero boundary data pass to every shifted-power defect, including at the
strictly positive shift `b`. -/
theorem joinedZeroBoundary_shiftPowerDefect (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) (hf : JoinedZeroBoundary U f) :
    JoinedZeroBoundary U (fun x => shiftPowerDefect n b (f x)) := by
  intro x hx
  simp [shiftPowerDefect, hf x hx]

/-- Subtracting the baseline `b ^ n` does not change the nonconstant-weight
ordered Dirichlet energy. -/
theorem orderedDirichletEnergy_joined_shiftPowerDefect
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    orderedDirichletEnergy (joinedConductance U)
        (fun x => shiftPowerDefect n b (f x)) =
      orderedDirichletEnergy (joinedConductance U)
        (fun x => shift b (f x) ^ n) := by
  unfold orderedDirichletEnergy shiftPowerDefect
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Exact expansion of the defect's second moment into the `2 * n` and `n`
shifted moments and the total joined mass, including doubled boundary mass. -/
theorem orderedVertexMoment_joined_shiftPowerDefect_eq
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect n b (f x)) =
      joinedShiftPowerMoment U (2 * n) b f -
        2 * b ^ n * joinedShiftPowerMoment U n b f +
        2 * area U * b ^ (2 * n) := by
  unfold orderedVertexMoment joinedShiftPowerMoment shiftPowerDefect
  calc
    (∑ x, joinedWeight U x * (shift b (f x) ^ n - b ^ n) ^ 2) =
        (∑ x, joinedWeight U x * shift b (f x) ^ (2 * n)) -
          (∑ x, 2 * b ^ n * (joinedWeight U x * shift b (f x) ^ n)) +
          (∑ x, joinedWeight U x * b ^ (2 * n)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [show 2 * n = n * 2 by omega, pow_mul]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, total_joinedWeight]

/-- Zero-boundary exponent doubling from the native Poincare comparison and
signed-source absorption.  The source equation and every original bond weight
are retained; no source positivity or unit-conductance assumption is added. -/
theorem orderedVertexMoment_joined_shiftPowerDefect_le_eight_width_sq_source_sq_mul_lowerMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U n b f B)
    (hf : JoinedZeroBoundary U f) :
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect n b (f x)) ≤
      8 * (U.m : ℝ) ^ 2 * (n : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U n b f := by
  have hp := orderedVertexMoment_joined_le_half_width_sq_mul_dirichlet
    U (fun x => shiftPowerDefect n b (f x))
      (joinedZeroBoundary_shiftPowerDefect U n b f hf)
  rw [orderedDirichletEnergy_joined_shiftPowerDefect] at hp
  have he := orderedDirichletEnergy_joined_halfPower_le_sixteen_source_sq_mul_lowerMoment
    U n hb f B hB hqjoin
  calc
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect n b (f x)) ≤
        (U.m : ℝ) ^ 2 / 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) := hp
    _ ≤ (U.m : ℝ) ^ 2 / 2 *
        (16 * (n : ℝ) ^ 2 * β ^ 2 * bondShiftLowerMoment U n b f) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 8 * (U.m : ℝ) ^ 2 * (n : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U n b f := by ring

/-- The same exponent-doubling estimate written directly for the literal
`2 * n` shifted moment, with its exact lower-power and baseline terms. -/
theorem joinedShiftPowerMoment_two_mul_le_eight_width_sq_source_sq_mul_lowerMoment
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv n b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U n b f B)
    (hf : JoinedZeroBoundary U f) :
    joinedShiftPowerMoment U (2 * n) b f ≤
      2 * b ^ n * joinedShiftPowerMoment U n b f -
        2 * area U * b ^ (2 * n) +
        8 * (U.m : ℝ) ^ 2 * (n : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U n b f := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_le_eight_width_sq_source_sq_mul_lowerMoment
    U n hb f B hB hqjoin hf
  rw [orderedVertexMoment_joined_shiftPowerDefect_eq] at h
  linarith

/-- Successor exponent doubling with the previous half-power energy retained.
The coefficient `2 * m^2 * (n+1)^2 * β^2` is exactly the Poincare scaling of
the predecessor defect in the existing energy recurrence. -/
theorem orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le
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
      8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by
  have hp := orderedVertexMoment_joined_le_half_width_sq_mul_dirichlet
    U (fun x => shiftPowerDefect (n + 1) b (f x))
      (joinedZeroBoundary_shiftPowerDefect U (n + 1) b f hf)
  rw [orderedDirichletEnergy_joined_shiftPowerDefect] at hp
  have he := orderedDirichletEnergy_joined_halfPower_succ_add_four_source_sq_mul_halfPower_le
    U n hb f B hB hqjoin
  calc
    orderedVertexMoment (joinedWeight U)
        (fun x => shiftPowerDefect (n + 1) b (f x)) +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
        ((U.m : ℝ) ^ 2 / 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ (n + 1))) +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) := add_le_add hp (le_refl _)
    _ = (U.m : ℝ) ^ 2 / 2 *
        (orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ (n + 1)) +
          4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
            orderedDirichletEnergy (joinedConductance U)
              (fun x => shift b (f x) ^ n)) := by ring
    _ ≤ (U.m : ℝ) ^ 2 / 2 *
        (16 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by ring

/-- Direct `2 * (n + 1)` shifted-moment form of the defect-retaining successor
estimate.  No predecessor energy is discarded from the left-hand side. -/
theorem joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le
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
        8 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := by
  have h := orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le
    U n hb f B hB hqjoin hf
  rw [orderedVertexMoment_joined_shiftPowerDefect_eq] at h
  linarith

#print axioms shiftPowerDefect
#print axioms joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le
#print axioms joinedShiftPowerMoment
#print axioms joinedZeroBoundary_shiftPowerDefect
#print axioms orderedDirichletEnergy_joined_shiftPowerDefect
#print axioms orderedVertexMoment_joined_shiftPowerDefect_eq
#print axioms orderedVertexMoment_joined_shiftPowerDefect_le_eight_width_sq_source_sq_mul_lowerMoment
#print axioms joinedShiftPowerMoment_two_mul_le_eight_width_sq_source_sq_mul_lowerMoment
#print axioms orderedVertexMoment_joined_shiftPowerDefect_succ_add_predecessorEnergy_le

end

end SquareIce.CellGrid.Rect
