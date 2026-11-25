/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualTranslationObstruction

/-!
# Mean excess and row variance in the common-boundary residual

At exponent one the normalized shifted-power defect on the common left rows
has an exact centred-moment decomposition.  It is the square of the mean
excess over the shift plus the coordinate-weighted row variance.  The latter
is invariant under positive common translation, while the mean excess grows
linearly and the actual residual grows quadratically.

This yields a same-source obstruction stronger than a majorant-gap estimate:
positive common translations preserve the literal joined-gradient source and
its uniform bond bound, but make both the normalized and unnormalised actual
left-boundary residuals arbitrarily large.  These are residuals in the native
fixed-cell recurrence, not a new bound on the separate physical changing-cell
residual, a minimizing-pair identification, or a Moser iteration.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private lemma normalized_weighted_centred_second_moment {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (mass : ℝ) (hmass : mass ≠ 0)
    (hsum : ∑ i, w i = mass) :
    mass⁻¹ * ∑ i, w i * (x i - mass⁻¹ * ∑ i, w i * x i) ^ 2 =
      mass⁻¹ * ∑ i, w i * x i ^ 2 -
        (mass⁻¹ * ∑ i, w i * x i) ^ 2 := by
  classical
  let μ : ℝ := mass⁻¹ * ∑ i, w i * x i
  have hexpand :
      (∑ i, w i * (x i - μ) ^ 2) =
        (∑ i, w i * x i ^ 2) - 2 * μ * (∑ i, w i * x i) + μ ^ 2 * mass := by
    calc
      (∑ i, w i * (x i - μ) ^ 2) =
          ∑ i, ((w i * x i ^ 2 - 2 * μ * (w i * x i)) + μ ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  have hraw :
      (∑ i, w i * (x i - mass⁻¹ * ∑ i, w i * x i) ^ 2) =
        (∑ i, w i * x i ^ 2) -
          2 * mass⁻¹ * (∑ i, w i * x i) ^ 2 +
            (mass⁻¹ * (∑ i, w i * x i)) ^ 2 * mass := by
    dsimp [μ] at hexpand
    convert hexpand using 1
    all_goals ring
  rw [hraw]
  field_simp
  ring

/-- Coordinate-weighted variance of the shifted values on the common left rows. -/
def joinedLeftRowVariance (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  (U.n : ℝ)⁻¹ * ∑ j : Fin (U.n + 1), coordWeight U.n j *
    (shift b (f (Sum.inl (0, j))) -
      joinedNormalizedLeftRowShiftMoment U 1 b f) ^ 2

/-- The centred second moment is the second moment minus the squared mean. -/
theorem joinedLeftRowVariance_eq_shiftMoment_two_sub_mean_sq
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedLeftRowVariance U b f =
      joinedNormalizedLeftRowShiftMoment U (2 * 1) b f -
        (joinedNormalizedLeftRowShiftMoment U 1 b f) ^ 2 := by
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  simpa only [joinedLeftRowVariance, joinedNormalizedLeftRowShiftMoment,
    joinedLeftRowShiftMoment, Nat.mul_one, pow_one, pow_two] using
    normalized_weighted_centred_second_moment
      (fun j : Fin (U.n + 1) => coordWeight U.n j)
      (fun j => shift b (f (Sum.inl (0, j)))) (U.n : ℝ) hn
      (coordWeight_sum U.hn)

/-- The coordinate-weighted variance is nonnegative. -/
theorem joinedLeftRowVariance_nonneg (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) : 0 ≤ joinedLeftRowVariance U b f := by
  unfold joinedLeftRowVariance
  have hn : 0 ≤ (U.n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact mul_nonneg hn (Finset.sum_nonneg fun j _ =>
    mul_nonneg (coordWeight_pos j).le (sq_nonneg _))

/-- The exponent-one boundary defect separates into its squared mean excess
and the weighted variance of its shifted row values. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) =
      (joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 +
        joinedLeftRowVariance U b f := by
  have hgap := joinedNormalizedLeftRowShiftMoment_sub_baseline_sub_defect U 1 b f
  have hvar := joinedLeftRowVariance_eq_shiftMoment_two_sub_mean_sq U b f
  norm_num only [Nat.mul_one, pow_one, pow_two] at hgap hvar ⊢
  linarith

/-- The squared excess of the mean shifted row value is at most the actual
normalized boundary residual. -/
theorem meanExcess_sq_le_joinedNormalizedLeftRowMoment_shiftPowerDefect_one
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    (joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 ≤
      joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance]
  exact le_add_of_nonneg_right (joinedLeftRowVariance_nonneg U b f)

/-- The weighted row variance is at most the actual normalized residual. -/
theorem joinedLeftRowVariance_le_normalizedDefect_one
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedLeftRowVariance U b f ≤
      joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Positive common translation leaves the centred row variance unchanged. -/
theorem joinedLeftRowVariance_add_const
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c) :
    joinedLeftRowVariance U b (fun x => f x + c) =
      joinedLeftRowVariance U b f := by
  classical
  have hshift (x : JoinedVertex U) :
      shift b (f x + c) = shift b (f x) + c := by
    simp [shift, max_eq_left (hf x).le,
      max_eq_left (add_nonneg (hf x).le hc)]
    ring
  have hmean := joinedNormalizedLeftRowShiftMoment_one_add_const U b f hf hc
  unfold joinedLeftRowVariance
  simp_rw [hshift, hmean]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact quadratic covariance of the actual normalized residual under a
positive common translation. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_one_add_const
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x)
    {c : ℝ} (hc : 0 ≤ c) :
    joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x + c)) =
      joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x)) +
        2 * (joinedNormalizedLeftRowShiftMoment U 1 b f - b) * c + c ^ 2 := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance,
    joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance,
    joinedNormalizedLeftRowShiftMoment_one_add_const U b f hf hc,
    joinedLeftRowVariance_add_const U b f hf hc]
  ring

/-- **Source-invariant unboundedness of the actual normalized boundary
residual.**  This strengthens the residual-majorant-gap obstruction: the
residual itself, not only the gap above it, exceeds every threshold after a
sufficiently large common translation. -/
theorem exists_add_const_sameSource_normalizedLeftRowResidual_gt
    (U : Rect) {b β : ℝ} (f : JoinedVertex U → ℝ)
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
      C < joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x + c)) := by
  let μ : ℝ := joinedNormalizedLeftRowShiftMoment U 1 b f - b
  let c : ℝ := |C| + |μ| + 1
  have hμ : -|μ| ≤ μ := neg_abs_le μ
  have hc : 0 < c := by dsimp [c]; positivity
  have hmean := joinedNormalizedLeftRowShiftMoment_one_add_const U b f hf hc.le
  have hlower := meanExcess_sq_le_joinedNormalizedLeftRowMoment_shiftPowerDefect_one
    U b (fun x => f x + c)
  rw [hmean] at hlower
  have hlarge : |C| + 1 ≤
      joinedNormalizedLeftRowShiftMoment U 1 b f + c - b := by
    dsimp [c, μ] at hμ ⊢
    linarith
  have hnonneg : 0 ≤
      (joinedNormalizedLeftRowShiftMoment U 1 b f + c - b) + (|C| + 1) := by
    have := abs_nonneg C
    linarith
  have hprod : 0 ≤
      ((joinedNormalizedLeftRowShiftMoment U 1 b f + c - b) - (|C| + 1)) *
        ((joinedNormalizedLeftRowShiftMoment U 1 b f + c - b) + (|C| + 1)) :=
    mul_nonneg (sub_nonneg.mpr hlarge) hnonneg
  have hsq : (|C| + 1) ^ 2 ≤
      (joinedNormalizedLeftRowShiftMoment U 1 b f + c - b) ^ 2 := by
    nlinarith
  have hC : C < (|C| + 1) ^ 2 := by
    nlinarith [sq_nonneg |C|, le_abs_self C]
  refine ⟨c, hc, fun x => add_pos_of_pos_of_nonneg (hf x) hc.le, hB,
    joinedGenerator_source_one_add_const U b f hf hc.le, ?_⟩
  exact lt_of_lt_of_le hC (le_trans hsq hlower)

/-- The unnormalised two-adjoint left-boundary residual is likewise
unbounded over positive fields with one fixed source and bond bound. -/
theorem exists_add_const_sameSource_leftBoundaryResidual_gt
    (U : Rect) {b β : ℝ} (f : JoinedVertex U → ℝ)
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
      C < joinedLeftBoundaryMoment U
        (fun x => shiftPowerDefect 1 b (f x + c)) := by
  obtain ⟨c, hc, hpos, hbound, hsource, hD⟩ :=
    exists_add_const_sameSource_normalizedLeftRowResidual_gt
      U f hf hB (C / (2 * area U))
  refine ⟨c, hc, hpos, hbound, hsource, ?_⟩
  rw [joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment]
  have h2A : 0 < 2 * area U := mul_pos (by norm_num) (area_pos U)
  have hmul := (div_lt_iff₀ h2A).mp hD
  nlinarith

end

end SquareIce.CellGrid.Rect
