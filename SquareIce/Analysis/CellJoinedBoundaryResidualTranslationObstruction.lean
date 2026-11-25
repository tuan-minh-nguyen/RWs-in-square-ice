/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualShiftControl

/-!
# Translation sensitivity of the common-boundary residual comparison

At exponent one, translating both adjoint fields by the same positive constant
does not change their joined gradient or native source equation.  It does,
however, change the difference between the shifted-row majorant and the actual
common-boundary residual by an exact amount proportional to the translation.

Consequently there is no finite bound on that residual-majorant gap which is
determined by the source field and its uniform bound alone: on every nonempty
joined cell, arbitrarily large gaps occur for positive fields having the same
source.  This is a changing-field obstruction, not a statistical estimate or a
claim about minimizing pairs.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- First shifted row moments translate by the common field translation.  The
positive-field hypothesis makes both positive-part shifts explicit; the exact
coordinate-weight sum supplies the constant term. -/
theorem joinedNormalizedLeftRowShiftMoment_one_add_const
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c) :
    joinedNormalizedLeftRowShiftMoment U 1 b (fun x => f x + c) =
      joinedNormalizedLeftRowShiftMoment U 1 b f + c := by
  classical
  have hshift (x : JoinedVertex U) :
      shift b (f x + c) = shift b (f x) + c := by
    simp [shift, max_eq_left (hf x).le,
      max_eq_left (add_nonneg (hf x).le hc)]
    ring
  unfold joinedNormalizedLeftRowShiftMoment joinedLeftRowShiftMoment
  simp_rw [hshift, pow_one, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, coordWeight_sum U.hn]
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  field_simp

/-- Exact covariance of the area-weighted residual-majorant gap under a common
translation of both adjoint fields.  Unlike the one-field recurrence, this is
a two-field comparison: the same fixed cell and shift are used on both sides. -/
theorem joinedResidualMajorantGap_one_add_const
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c) :
    (4 * area U * joinedNormalizedLeftRowShiftMoment U (2 * 1) b
          (fun x => f x + c) - 4 * area U * b ^ (2 * 1)) -
        4 * area U * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x + c)) =
      ((4 * area U * joinedNormalizedLeftRowShiftMoment U (2 * 1) b f -
          4 * area U * b ^ (2 * 1)) -
        4 * area U * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x))) +
      8 * area U * b * c := by
  have htrans := joinedNormalizedLeftRowShiftMoment_one_add_const U b f hf hc
  have hnew := joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect
    U 1 b (fun x => f x + c)
  have hold := joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect U 1 b f
  linear_combination 4 * area U * hnew - 4 * area U * hold +
    8 * area U * b * htrans

/-- Common translation preserves the literal exponent-one joined-gradient
source, including the identical bond field on the right-hand side. -/
theorem joinedGenerator_source_one_add_const
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c) :
    -∑ x, joinedWeight U x * phiDeriv 1 b (f x + c) *
        generatorIncrement (joinedGenerator U) (fun y => f y + c) x =
      bondDerivativeSource U 1 b (fun x => f x + c)
        (fun z => f (copyVertex U z.1 (rightEndpoint U z.2)) -
          f (copyVertex U z.1 (leftEndpoint U z.2))) := by
  have h := joinedGenerator_source_one_of_positive U b (fun x => f x + c)
    (fun x => add_pos_of_pos_of_nonneg (hf x) hc)
  simpa only [add_sub_add_right_eq_sub] using h

/-- **Source-invariant unbounded residual-gap obstruction.**  For every real
threshold there is a positive common translation with the same native source
identity and the same uniform joined-gradient bound whose residual-majorant
gap exceeds that threshold.  No source smallness or residual negligibility is
assumed. -/
theorem exists_add_const_sameSource_residualMajorantGap_gt
    (U : Rect) {b β : ℝ} (hb : 0 < b) (f : JoinedVertex U → ℝ)
    (hf : ∀ x, 0 < f x)
    (hB : ∀ z : Bool × Edge U, |f (copyVertex U z.1 (rightEndpoint U z.2)) -
      f (copyVertex U z.1 (leftEndpoint U z.2))| ≤ β) (C : ℝ) :
    ∃ c > 0, (∀ x, 0 < f x + c) ∧
      (∀ z : Bool × Edge U, |f (copyVertex U z.1 (rightEndpoint U z.2)) -
        f (copyVertex U z.1 (leftEndpoint U z.2))| ≤ β) ∧
      (-∑ x, joinedWeight U x * phiDeriv 1 b (f x + c) *
          generatorIncrement (joinedGenerator U) (fun y => f y + c) x =
        bondDerivativeSource U 1 b (fun x => f x + c)
          (fun z => f (copyVertex U z.1 (rightEndpoint U z.2)) -
            f (copyVertex U z.1 (leftEndpoint U z.2)))) ∧
      C < (4 * area U * joinedNormalizedLeftRowShiftMoment U (2 * 1) b
          (fun x => f x + c) - 4 * area U * b ^ (2 * 1)) -
        4 * area U * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x + c)) := by
  let c : ℝ := (|C| + 1) / (8 * area U * b)
  have hA : 0 < area U := area_pos U
  have hden : 0 < 8 * area U * b := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hcval : 8 * area U * b * c = |C| + 1 := by
    dsimp [c]
    field_simp [ne_of_gt hA, ne_of_gt hb]
  have hrow := joinedNormalizedLeftRowMoment_shiftPowerDefect_add_baseline_le
    U 1 hb f
  have hmul := mul_le_mul_of_nonneg_left hrow
    (show 0 ≤ 4 * area U by positivity)
  have hgap0 : 0 ≤
      (4 * area U * joinedNormalizedLeftRowShiftMoment U (2 * 1) b f -
        4 * area U * b ^ (2 * 1)) -
        4 * area U * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x)) := by
    nlinarith
  have hgap := joinedResidualMajorantGap_one_add_const U b f hf hc.le
  refine ⟨c, hc, fun x => add_pos_of_pos_of_nonneg (hf x) hc.le, hB,
    joinedGenerator_source_one_add_const U b f hf hc.le, ?_⟩
  have hC : C ≤ |C| := le_abs_self C
  rw [hgap]
  nlinarith

end

end SquareIce.CellGrid.Rect
