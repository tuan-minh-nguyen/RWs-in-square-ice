/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.JoinedCell.CutoffSobolev

/-!
# A defect-retaining successor recurrence for finite-cell energy

The endpoint sum and difference of two shifted powers satisfy the
parallelogram identity. Applied on every positive bond of the joined cell,
this expresses the next endpoint moment together with the current half-power
energy as exactly twice the next lower-exponent moment.

Substituting this identity into the existing source-absorption inequality
retains the previous half-power energy as an explicit defect term. The
result is stated first for an arbitrary finite weighted generator with the
same rate, invariance, bond and Euler-source hypotheses, then for the actual
boundary-identified rectangular generator. A final restatement uses the
literal nonconstant-conductance ordered Dirichlet energy.

This remains a fixed-cell algebraic energy recurrence. The source equation
is retained as a hypothesis; no nonzero-stream identification, Moser or
Sobolev iteration, scale statistic, focal-slit estimate or physical response
is asserted.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Exact successor parallelogram identity on every original cell bond and
both of its copies. The summed endpoint moment and half-power gradient are
not separately bounded here. -/
theorem bondShiftMomentSum_succ_add_halfPower
    (U : Rect) (n : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    bondShiftMomentSum U (n + 1) b f + bondHalfPowerSum U n b f =
      2 * bondShiftLowerMoment U (n + 1) b f := by
  unfold bondShiftMomentSum bondHalfPowerSum bondShiftLowerMoment
    halfPowerIncrementSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Nat.add_sub_cancel]
  ring

/-- Source absorption at exponent `n + 1`, with the previous half-power
energy retained on the left. Dropping that nonnegative summand recovers the
existing successor bound; keeping it gives the sharper recurrence. -/
theorem bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le_of_generator
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (L : JoinedVertex U → JoinedVertex U → ℝ)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, joinedWeight U x * L x y = 0)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hbond : weightedHalfPowerSum (n + 1) b (joinedWeight U) (offDiag L) f =
      2 * bondHalfPowerSum U (n + 1) b f)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement L f x = bondDerivativeSource U (n + 1) b f B) :
    bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f ≤
      8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by
  have habs := bondHalfPowerSum_le_four_source_sq_mul_shiftMoment_of_generator
    U (n + 1) hb L hL hrow hcol f B hB hbond hqjoin
  have hid := bondShiftMomentSum_succ_add_halfPower U n b f
  calc
    bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f ≤
        (4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftMomentSum U (n + 1) b f) +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondHalfPowerSum U n b f := add_le_add habs (le_refl _)
    _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        (bondShiftMomentSum U (n + 1) b f + bondHalfPowerSum U n b f) := by
      ring
    _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        (2 * bondShiftLowerMoment U (n + 1) b f) := by rw [hid]
    _ = 8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by ring

/-- The defect-retaining successor recurrence on the literal joined
rectangular cell. Boundary mass doubling and both copies of every positive
bond are inherited unchanged from the native generator dictionary. -/
theorem bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B) :
    bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f ≤
      8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by
  exact bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le_of_generator
    U n hb (joinedGenerator U) (joinedGenerator_offDiag_nonneg U)
    (joinedGenerator_row U) (joinedGenerator_col U) f B hB
    (weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U (n + 1) b f) hqjoin

/-- Ordered-Dirichlet form of the successor recurrence. The two literal
ordered energies have exactly the same predecessor-defect constant as the
bond formulation; only the endpoint-moment constant doubles. -/
theorem orderedDirichletEnergy_joined_halfPower_succ_add_four_source_sq_mul_halfPower_le
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B) :
    orderedDirichletEnergy (joinedConductance U)
        (fun x => shift b (f x) ^ (n + 1)) +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      16 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by
  rw [orderedDirichletEnergy_joined_halfPower,
    orderedDirichletEnergy_joined_halfPower]
  have h := bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le
    U n hb f B hB hqjoin
  calc
    2 * bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          (2 * bondHalfPowerSum U n b f) =
        2 * (bondHalfPowerSum U (n + 1) b f +
          4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
            bondHalfPowerSum U n b f) := by ring
    _ ≤ 2 * (8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        bondShiftLowerMoment U (n + 1) b f := by ring

end

end SquareIce.CellGrid.Rect
