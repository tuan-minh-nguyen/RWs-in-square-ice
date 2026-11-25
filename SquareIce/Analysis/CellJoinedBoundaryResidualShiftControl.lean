/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualNormalization

/-!
# Shifted-row control of the normalized nonzero-boundary residual

The normalized left-row defect has an exact gap below the shifted moment of
twice the exponent, after subtraction of the baseline.  The gap is twice the
`b ^ q` multiple of the excess of the shifted `q`-moment over its baseline.
Since `shift b t ≥ b` for positive `b`, this gap is nonnegative.  Thus the
residual is controlled without setting it to zero or discarding its sign.

The final theorem inserts this comparison into the successor estimate with
its coefficient `128`, predecessor energy, mixed lower power and original
negative baseline unchanged.  The additional negative baseline from the row
comparison is kept explicitly.  These are fixed-cell estimates, not residual
smallness, statistical control, or a completed iteration.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- A shifted row moment divided by the exact vertical coordinate mass. -/
def joinedNormalizedLeftRowShiftMoment (U : Rect) (q : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  (U.n : ℝ)⁻¹ * joinedLeftRowShiftMoment U q b f

/-- Every shifted row moment is at least its baseline when the shift is
strictly positive.  The coordinate weights, including their endpoint halves,
are summed exactly. -/
theorem b_pow_le_joinedNormalizedLeftRowShiftMoment (U : Rect) (q : ℕ)
    {b : ℝ} (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    b ^ q ≤ joinedNormalizedLeftRowShiftMoment U q b f := by
  classical
  have hn : 0 < (U.n : ℝ) := Nat.cast_pos.mpr U.hn
  have hshift (t : ℝ) : b ≤ shift b t := by
    unfold shift
    have : 0 ≤ max t 0 := le_max_right _ _
    linarith
  have hsum : b ^ q * (U.n : ℝ) ≤
      ∑ j : Fin (U.n + 1),
        coordWeight U.n j * shift b (f (Sum.inl (0, j))) ^ q := by
    calc
      b ^ q * (U.n : ℝ) = ∑ j : Fin (U.n + 1),
          coordWeight U.n j * b ^ q := by
        rw [← Finset.sum_mul, coordWeight_sum U.hn]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb.le (hshift _) q) (coordWeight_pos j).le
  rw [joinedNormalizedLeftRowShiftMoment, joinedLeftRowShiftMoment,
    inv_mul_eq_div]
  exact (le_div_iff₀ hn).2 hsum

/-- Exact normalized residual gap.  The left side is the shifted `2 * q`
row moment minus its baseline and minus the actual defect residual.  No sign
or nonzero boundary value is suppressed. -/
theorem joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect
    (U : Rect) (q : ℕ) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedNormalizedLeftRowShiftMoment U (2 * q) b f - b ^ (2 * q) -
        joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect q b (f x)) =
      2 * b ^ q *
        (joinedNormalizedLeftRowShiftMoment U q b f - b ^ q) := by
  rw [joinedNormalizedLeftRowMoment,
    joinedLeftRowMoment_shiftPowerDefect]
  unfold joinedNormalizedLeftRowShiftMoment
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  field_simp
  ring

/-- The normalized defect residual plus its baseline is at most the shifted
row moment of twice the exponent.  Equality holds exactly when the excess
shifted `q`-moment vanishes. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_add_baseline_le
    (U : Rect) (q : ℕ) {b : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) :
    joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect q b (f x)) + b ^ (2 * q) ≤
      joinedNormalizedLeftRowShiftMoment U (2 * q) b f := by
  have hgap := joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect
    U q b f
  have hbase := b_pow_le_joinedNormalizedLeftRowShiftMoment U q hb f
  have hbq : 0 ≤ b ^ q := pow_nonneg hb.le q
  nlinarith

/-- Successor estimate with the nonzero-boundary residual controlled by the
literal normalized shifted left rows.  The original `128` coefficient,
predecessor energy, mixed power and negative baseline are unchanged.  The
last term is the additional negative baseline furnished by the residual-gap
identity, not a cancellation of the preceding baseline. -/
theorem joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_shiftedLeftRowControl
    (U : Rect) (n : ℕ) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B) :
    joinedShiftPowerMoment U (2 * (n + 1)) b f +
        2 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ n) ≤
      2 * b ^ (n + 1) * joinedShiftPowerMoment U (n + 1) b f -
        2 * area U * b ^ (2 * (n + 1)) +
        128 * (U.m : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
          joinedShiftPowerMoment U (2 * n) b f +
        4 * area U * joinedNormalizedLeftRowShiftMoment U
          (2 * (n + 1)) b f -
        4 * area U * b ^ (2 * (n + 1)) := by
  have h := joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual
    U n hb f B hB hqjoin
  have hrow := joinedNormalizedLeftRowMoment_shiftPowerDefect_add_baseline_le
    U (n + 1) hb f
  have harea : 0 ≤ 4 * area U := mul_nonneg (by norm_num) (area_pos U).le
  have hmul := mul_le_mul_of_nonneg_left hrow harea
  nlinarith

end

end SquareIce.CellGrid.Rect
