/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedMoserIteration
import SquareIce.Analysis.CellJoinedMoserBaseEstimate

set_option warningAsError true

/-!
# Residual-retaining pointwise bound from the joined-cell Moser iteration

The dyadic maximum estimate previously ended with the normalized second
shifted moment, while the initial estimate with its boundary residual was a
separate theorem.  This module joins them at exponent zero.  The source
coefficient `128`, the baseline `b`, and the literal normalized left-row
residual are all retained.  A second form exposes its mean-excess and
oscillation decomposition.

The theorem is conditional on the same joined-generator Euler/source identity
at every power.  It does not identify a changing-cell law, estimate the
residual probabilistically, or specialize it to zero.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- The dyadic joined-cell maximum estimate with its initial source and
boundary-residual budget inserted.  Neither the positive shift nor the
left-row residual is discarded. -/
theorem joinedMoser_shift_sq_le_base_add_source_normalizedLeftRowResidual
    (U : Rect) (hU : U.m = U.n) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hshift : (U.m : ℝ) * β ≤ b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin : ∀ n : ℕ,
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B)
    (x : JoinedVertex U) :
    shift b (f x) ^ 2 ≤ (2 : ℝ) ^ 16 *
      (b + Real.sqrt (128 * (U.m : ℝ) ^ 2 * β ^ 2 +
        2 * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x)))) ^ 2 := by
  have hmax := joinedMoser_shift_sq_le_of_generator U hU hb hβ hshift
    (joinedGenerator U) (joinedGenerator_offDiag_nonneg U)
    (joinedGenerator_row U) (joinedGenerator_col U) f B hB
    (fun n => weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U (n + 1) b f)
    hqjoin x
  have hbase :=
    normalized_joinedShiftPowerMoment_two_le_base_add_source_residual
      U hb f B hB (hqjoin 0)
  exact hmax.trans (mul_le_mul_of_nonneg_left hbase (by positivity))

/-- The same pointwise estimate with the initial residual separated into its
squared mean excess and its coordinate-weighted ordered-pair oscillation. -/
theorem joinedMoser_shift_sq_le_base_add_source_meanExcess_oscillation
    (U : Rect) (hU : U.m = U.n) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hshift : (U.m : ℝ) * β ≤ b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin : ∀ n : ℕ,
      -∑ x, joinedWeight U x * phiDeriv (n + 1) b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U (n + 1) b f B)
    (x : JoinedVertex U) :
    shift b (f x) ^ 2 ≤ (2 : ℝ) ^ 16 *
      (b + Real.sqrt (128 * (U.m : ℝ) ^ 2 * β ^ 2 +
        2 * ((joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 +
          (2 * (U.n : ℝ) ^ 2)⁻¹ * joinedLeftRowOscillation U b f))) ^ 2 := by
  rw [← joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_oscillation]
  exact joinedMoser_shift_sq_le_base_add_source_normalizedLeftRowResidual
    U hU hb hβ hshift f B hB hqjoin x

end

end SquareIce.CellGrid.Rect
