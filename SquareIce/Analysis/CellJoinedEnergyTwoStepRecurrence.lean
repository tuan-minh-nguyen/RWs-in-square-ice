/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedEnergyRecurrence

/-!
# A two-successor defect recurrence for finite-cell energy

Adding the defect-retaining successor estimates at exponents `n + 1` and
`n + 2` gives a genuine two-successor estimate. Both earlier half-power
energies remain on the left: the immediate predecessor has coefficient
`1 + 4 * (n + 2)^2 * β^2`, including the additional unscaled copy obtained by
adding the two inequalities, and the oldest energy has coefficient
`4 * (n + 1)^2 * β^2`. The lower-exponent moments at both successors remain
on the right.

The general result permits different source fields at the two steps while
retaining every rate, off-diagonal, invariance, source-bound, bond-dictionary
and signed Euler-source hypothesis. Specializations use the literal joined
rectangular generator and its ordered Dirichlet energy. There is no cutoff,
artificial recurrence cap, statistical premise or scale-limit assertion.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Two applications of the source-absorption successor recurrence. The two
source fields may differ. Both bond dictionaries and both signed Euler-source
identities are required, and neither earlier energy is discarded. -/
theorem bondHalfPowerSum_twoStep_defect_le_of_generator
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (L : JoinedVertex U → JoinedVertex U → ℝ)
    (hL : ∀ x y, x ≠ y → 0 ≤ L x y)
    (hrow : ∀ x, ∑ y, L x y = 0)
    (hcol : ∀ y, ∑ x, joinedWeight U x * L x y = 0)
    (f : JoinedVertex U → ℝ) (B₀ B₁ : Bool × Edge U → ℝ)
    (hB₀ : ∀ z, |B₀ z| ≤ β) (hB₁ : ∀ z, |B₁ z| ≤ β)
    (hbond₀ : weightedHalfPowerSum (n + 1) b (joinedWeight U) (offDiag L) f =
      2 * bondHalfPowerSum U (n + 1) b f)
    (hbond₁ : weightedHalfPowerSum (n + 2) b (joinedWeight U) (offDiag L) f =
      2 * bondHalfPowerSum U (n + 2) b f)
    (hqjoin₀ :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement L f x = bondDerivativeSource U (n + 1) b f B₀)
    (hqjoin₁ :
      -∑ x, joinedWeight U x * phiDeriv (n + 2) b (f x) *
        generatorIncrement L f x = bondDerivativeSource U (n + 2) b f B₁) :
    bondHalfPowerSum U (n + 2) b f +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f ≤
      8 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f +
        8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := by
  have h₁ := bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le_of_generator
    U n hb L hL hrow hcol f B₀ hB₀ hbond₀ hqjoin₀
  have h₂ := bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le_of_generator
    U (n + 1) hb L hL hrow hcol f B₁ hB₁ hbond₁ hqjoin₁
  calc
    bondHalfPowerSum U (n + 2) b f +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f =
      (bondHalfPowerSum U (n + 2) b f +
          4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
            bondHalfPowerSum U (n + 1) b f) +
        (bondHalfPowerSum U (n + 1) b f +
          4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
            bondHalfPowerSum U n b f) := by ring
    _ ≤ (8 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f) +
        (8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f) := add_le_add h₂ h₁

/-- The two-successor defect recurrence on the literal joined rectangular
cell, allowing independent source data at its two Euler equations. -/
theorem bondHalfPowerSum_twoStep_defect_le
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B₀ B₁ : Bool × Edge U → ℝ)
    (hB₀ : ∀ z, |B₀ z| ≤ β) (hB₁ : ∀ z, |B₁ z| ≤ β)
    (hqjoin₀ :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B₀)
    (hqjoin₁ :
      -∑ x, joinedWeight U x * phiDeriv (n + 2) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 2) b f B₁) :
    bondHalfPowerSum U (n + 2) b f +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 * bondHalfPowerSum U n b f ≤
      8 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f +
        8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := by
  exact bondHalfPowerSum_twoStep_defect_le_of_generator
    U n hb (joinedGenerator U) (joinedGenerator_offDiag_nonneg U)
    (joinedGenerator_row U) (joinedGenerator_col U) f B₀ B₁ hB₀ hB₁
    (weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U (n + 1) b f)
    (weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U (n + 2) b f)
    hqjoin₀ hqjoin₁

/-- Ordered-Dirichlet form of the two-successor defect recurrence. The three
ordered energies have the same coefficients as twice the bond energies; both
right-hand lower moments retain the native factor `16`. -/
theorem orderedDirichletEnergy_joined_halfPower_twoStep_defect_le
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B₀ B₁ : Bool × Edge U → ℝ)
    (hB₀ : ∀ z, |B₀ z| ≤ β) (hB₁ : ∀ z, |B₁ z| ≤ β)
    (hqjoin₀ :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B₀)
    (hqjoin₁ :
      -∑ x, joinedWeight U x * phiDeriv (n + 2) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 2) b f B₁) :
    orderedDirichletEnergy (joinedConductance U)
        (fun x => shift b (f x) ^ (n + 2)) +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ (n + 1)) +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      16 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f +
        16 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := by
  rw [orderedDirichletEnergy_joined_halfPower,
    orderedDirichletEnergy_joined_halfPower,
    orderedDirichletEnergy_joined_halfPower]
  have h := bondHalfPowerSum_twoStep_defect_le U n hb f B₀ B₁ hB₀ hB₁ hqjoin₀ hqjoin₁
  calc
    2 * bondHalfPowerSum U (n + 2) b f +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          (2 * bondHalfPowerSum U (n + 1) b f) +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          (2 * bondHalfPowerSum U n b f) =
      2 * (bondHalfPowerSum U (n + 2) b f +
        (1 + 4 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2) *
          bondHalfPowerSum U (n + 1) b f +
        4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondHalfPowerSum U n b f) := by ring
    _ ≤ 2 * (8 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f +
        8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16 * ((n + 2 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 2) b f +
        16 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          bondShiftLowerMoment U (n + 1) b f := by ring

end

end SquareIce.CellGrid.Rect
