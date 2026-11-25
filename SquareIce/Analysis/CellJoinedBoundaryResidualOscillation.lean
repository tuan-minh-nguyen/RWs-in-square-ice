/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualRowVariance

/-!
# Pair oscillation in the common-boundary residual

The coordinate-weighted row variance is an explicit average of squared
pair differences.  Consequently every unequal pair of shifted values on the
identified left rows gives a positive lower bound for the actual normalized
exponent-one boundary residual.  In particular, that residual vanishes
exactly when every shifted left-row value is the baseline.

The last theorem substitutes this exact decomposition in the native exponent-one
successor recurrence.  Its source and bond hypotheses, predecessor energy,
mixed lower-power term, baselines, coefficient `128`, and residual terms are
unchanged.  These are fixed-cell statements, not residual smallness or Moser
iteration.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- Ordered pair oscillation of the shifted values on the identified left
rows.  Both coordinate-weight factors, including endpoint halves, are kept. -/
def joinedLeftRowOscillation (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ j : Fin (U.n + 1), ∑ k : Fin (U.n + 1),
    coordWeight U.n j * coordWeight U.n k *
      (shift b (f (Sum.inl (0, j))) -
        shift b (f (Sum.inl (0, k)))) ^ 2

private lemma weighted_pair_sub_sq_sum {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (mass : ℝ) (hsum : ∑ i, w i = mass) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * mass * (∑ i, w i * x i ^ 2) -
        2 * (∑ i, w i * x i) ^ 2 := by
  classical
  let S1 : ℝ := ∑ i, w i * x i
  let S2 : ℝ := ∑ i, w i * x i ^ 2
  have hinner (i : ι) :
      (∑ j, w i * w j * (x i - x j) ^ 2) =
        (w i * x i ^ 2) * mass - 2 * (w i * x i) * S1 + w i * S2 := by
    calc
      (∑ j, w i * w j * (x i - x j) ^ 2) =
          ∑ j, ((w i * x i ^ 2) * w j -
            (2 * (w i * x i)) * (w j * x j) + w i * (w j * x j ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (w i * x i ^ 2) * (∑ j, w j) -
          (2 * (w i * x i)) * (∑ j, w j * x j) +
            w i * (∑ j, w j * x j ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
      _ = _ := by rw [hsum]
  calc
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
        ∑ i, ((w i * x i ^ 2) * mass -
          2 * (w i * x i) * S1 + w i * S2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ = S2 * mass - (2 * S1) * S1 + mass * S2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, S1, S2, hsum]
    _ = _ := by dsimp [S1, S2]; ring

/-- The exact ordered-pair form of the coordinate-weighted row variance. -/
theorem joinedLeftRowOscillation_eq_two_n_sq_mul_leftRowVariance
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedLeftRowOscillation U b f =
      2 * (U.n : ℝ) ^ 2 * joinedLeftRowVariance U b f := by
  rw [joinedLeftRowVariance_eq_shiftMoment_two_sub_mean_sq]
  unfold joinedLeftRowOscillation joinedNormalizedLeftRowShiftMoment
    joinedLeftRowShiftMoment
  norm_num only [Nat.mul_one, pow_one]
  rw [weighted_pair_sub_sq_sum
    (fun j : Fin (U.n + 1) => coordWeight U.n j)
    (fun j => shift b (f (Sum.inl (0, j)))) (U.n : ℝ)
    (coordWeight_sum U.hn)]
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  field_simp [hn]

/-- Equivalent normalized form of the exact pair-oscillation identity. -/
theorem joinedLeftRowVariance_eq_inv_two_n_sq_mul_oscillation
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedLeftRowVariance U b f =
      (2 * (U.n : ℝ) ^ 2)⁻¹ * joinedLeftRowOscillation U b f := by
  rw [joinedLeftRowOscillation_eq_two_n_sq_mul_leftRowVariance]
  have hn0 : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  field_simp [hn0]

/-- Each ordered pair contributes with its exact positive product weight to
the variance bound. -/
theorem coordWeight_pair_shift_sub_sq_le_two_n_sq_mul_leftRowVariance
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ)
    (j k : Fin (U.n + 1)) :
    coordWeight U.n j * coordWeight U.n k *
        (shift b (f (Sum.inl (0, j))) -
          shift b (f (Sum.inl (0, k)))) ^ 2 ≤
      2 * (U.n : ℝ) ^ 2 * joinedLeftRowVariance U b f := by
  classical
  rw [← joinedLeftRowOscillation_eq_two_n_sq_mul_leftRowVariance]
  unfold joinedLeftRowOscillation
  have hinner : coordWeight U.n j * coordWeight U.n k *
      (shift b (f (Sum.inl (0, j))) -
        shift b (f (Sum.inl (0, k)))) ^ 2 ≤
      ∑ l : Fin (U.n + 1), coordWeight U.n j * coordWeight U.n l *
        (shift b (f (Sum.inl (0, j))) -
          shift b (f (Sum.inl (0, l)))) ^ 2 := by
    let a : Fin (U.n + 1) → ℝ := fun l =>
      coordWeight U.n j * coordWeight U.n l *
        (shift b (f (Sum.inl (0, j))) -
          shift b (f (Sum.inl (0, l)))) ^ 2
    change a k ≤ ∑ l, a l
    apply Finset.single_le_sum
    · intro l _
      exact mul_nonneg (mul_nonneg (coordWeight_pos _).le (coordWeight_pos _).le)
        (sq_nonneg _)
    · exact Finset.mem_univ k
  apply le_trans hinner
  let a : Fin (U.n + 1) → ℝ := fun i =>
    ∑ l : Fin (U.n + 1), coordWeight U.n i * coordWeight U.n l *
      (shift b (f (Sum.inl (0, i))) -
        shift b (f (Sum.inl (0, l)))) ^ 2
  change a j ≤ ∑ i, a i
  apply Finset.single_le_sum
  · intro i _
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (mul_nonneg (coordWeight_pos _).le (coordWeight_pos _).le)
      (sq_nonneg _)
  · exact Finset.mem_univ j

/-- The same exact pair weight gives a lower bound for the actual normalized
exponent-one residual, not just for its variance component. -/
theorem coordWeight_pair_shift_sub_sq_le_two_n_sq_mul_normalizedDefect_one
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ)
    (j k : Fin (U.n + 1)) :
    coordWeight U.n j * coordWeight U.n k *
        (shift b (f (Sum.inl (0, j))) -
          shift b (f (Sum.inl (0, k)))) ^ 2 ≤
      2 * (U.n : ℝ) ^ 2 * joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) := by
  calc
    _ ≤ 2 * (U.n : ℝ) ^ 2 * joinedLeftRowVariance U b f :=
      coordWeight_pair_shift_sub_sq_le_two_n_sq_mul_leftRowVariance U b f j k
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (joinedLeftRowVariance_le_normalizedDefect_one U b f) (by positivity)

/-- A unequal pair of shifted left-row values forces strictly positive
coordinate-weighted row variance. -/
theorem joinedLeftRowVariance_pos_of_shift_ne
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ)
    (j k : Fin (U.n + 1))
    (hjk : shift b (f (Sum.inl (0, j))) ≠
      shift b (f (Sum.inl (0, k)))) :
    0 < joinedLeftRowVariance U b f := by
  have hpair : 0 < coordWeight U.n j * coordWeight U.n k *
      (shift b (f (Sum.inl (0, j))) -
        shift b (f (Sum.inl (0, k)))) ^ 2 := by
    exact mul_pos (mul_pos (coordWeight_pos _) (coordWeight_pos _))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hjk))
  have hle := coordWeight_pair_shift_sub_sq_le_two_n_sq_mul_leftRowVariance
    U b f j k
  by_contra hnot
  have hzero : joinedLeftRowVariance U b f = 0 :=
    le_antisymm (le_of_not_gt hnot) (joinedLeftRowVariance_nonneg U b f)
  rw [hzero, mul_zero] at hle
  exact (not_lt_of_ge hle) hpair

/-- Zero variance is equivalent to constancy of every shifted row about its
actual coordinate-weighted mean. -/
theorem joinedLeftRowVariance_eq_zero_iff_forall_shift_eq_mean
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedLeftRowVariance U b f = 0 ↔
      ∀ j : Fin (U.n + 1), shift b (f (Sum.inl (0, j))) =
        joinedNormalizedLeftRowShiftMoment U 1 b f := by
  classical
  constructor
  · intro hV j
    unfold joinedLeftRowVariance at hV
    have hn : (0 : ℝ) < (U.n : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr U.hn)
    have hsum : (∑ k : Fin (U.n + 1), coordWeight U.n k *
        (shift b (f (Sum.inl (0, k))) -
          joinedNormalizedLeftRowShiftMoment U 1 b f) ^ 2) = 0 := by
      exact (mul_eq_zero.mp hV).resolve_left (ne_of_gt hn)
    have hterm : coordWeight U.n j *
        (shift b (f (Sum.inl (0, j))) -
          joinedNormalizedLeftRowShiftMoment U 1 b f) ^ 2 = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hsum j (Finset.mem_univ j)
      intro k _
      exact mul_nonneg (coordWeight_pos _).le (sq_nonneg _)
    have hsq : (shift b (f (Sum.inl (0, j))) -
        joinedNormalizedLeftRowShiftMoment U 1 b f) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (coordWeight_pos j))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst
    unfold joinedLeftRowVariance
    simp_rw [hconst]
    simp

/-- The actual normalized exponent-one residual is strictly positive whenever
two identified left rows have different shifted values. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_one_pos_of_shift_ne
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ)
    (j k : Fin (U.n + 1))
    (hjk : shift b (f (Sum.inl (0, j))) ≠
      shift b (f (Sum.inl (0, k)))) :
    0 < joinedNormalizedLeftRowMoment U
      (fun x => shiftPowerDefect 1 b (f x)) := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance]
  have hV := joinedLeftRowVariance_pos_of_shift_ne U b f j k hjk
  nlinarith [sq_nonneg (joinedNormalizedLeftRowShiftMoment U 1 b f - b)]

/-- Sharp zero criterion for the actual normalized exponent-one residual:
every shifted identified left-row value must be the baseline. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_zero_iff
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) = 0 ↔
      ∀ j : Fin (U.n + 1), shift b (f (Sum.inl (0, j))) = b := by
  constructor
  · intro hD
    have hdecomp :=
      joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance
        U b f
    have hVnonneg := joinedLeftRowVariance_nonneg U b f
    have hmeanSq : (joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 = 0 := by
      nlinarith [sq_nonneg (joinedNormalizedLeftRowShiftMoment U 1 b f - b)]
    have hVzero : joinedLeftRowVariance U b f = 0 := by
      nlinarith [sq_nonneg (joinedNormalizedLeftRowShiftMoment U 1 b f - b)]
    have hconst :=
      (joinedLeftRowVariance_eq_zero_iff_forall_shift_eq_mean U b f).mp hVzero
    have hmean : joinedNormalizedLeftRowShiftMoment U 1 b f = b :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hmeanSq)
    intro j
    rw [hconst j, hmean]
  · intro hrows
    unfold joinedNormalizedLeftRowMoment joinedLeftRowMoment shiftPowerDefect
    simp_rw [hrows]
    norm_num

/-- Exact mean-excess/ordered-pair-oscillation decomposition of the actual
normalized exponent-one residual. -/
theorem joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_oscillation
    (U : Rect) (b : ℝ) (f : JoinedVertex U → ℝ) :
    joinedNormalizedLeftRowMoment U
        (fun x => shiftPowerDefect 1 b (f x)) =
      (joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 +
        (2 * (U.n : ℝ) ^ 2)⁻¹ * joinedLeftRowOscillation U b f := by
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_variance,
    joinedLeftRowVariance_eq_inv_two_n_sq_mul_oscillation]

/-- Exponent-one successor recurrence with its actual normalized boundary
residual separated into squared mean excess and ordered pair oscillation.
The `0`-power predecessor energy, zero-order shifted moment, coefficient
`128`, both baseline terms, and literal joined source/bond hypotheses remain. -/
theorem joinedShiftPowerMoment_two_add_predecessorEnergy_le_vertexMoment_add_meanExcess_sq_add_oscillation
    (U : Rect) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv 1 b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U 1 b f B) :
    joinedShiftPowerMoment U 2 b f +
        2 * (U.m : ℝ) ^ 2 * β ^ 2 *
          orderedDirichletEnergy (joinedConductance U)
            (fun x => shift b (f x) ^ 0) ≤
      2 * b * joinedShiftPowerMoment U 1 b f -
        2 * area U * b ^ 2 +
        128 * (U.m : ℝ) ^ 2 * β ^ 2 * joinedShiftPowerMoment U 0 b f +
        4 * area U *
          ((joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 +
            (2 * (U.n : ℝ) ^ 2)⁻¹ * joinedLeftRowOscillation U b f) := by
  have h :=
    joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual
      U 0 hb f B hB hqjoin
  rw [joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_oscillation]
    at h
  simpa only [Nat.zero_add, Nat.mul_zero, Nat.mul_one, pow_one,
    Nat.cast_one, one_pow, one_mul, mul_one] using h

end

end SquareIce.CellGrid.Rect
