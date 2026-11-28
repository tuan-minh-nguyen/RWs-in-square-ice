/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualOscillation

/-!
# The initial shifted-moment estimate in the joined-cell Moser recursion

At exponent one the common-boundary recursion contains the negative baseline
`-2 * area U * b ^ 2`.  Weighted Cauchy--Schwarz and the same recurrence bound
the squared deviation of the first moment from its baseline.  Together with
the initial recurrence this gives a closed second-moment estimate rather than
an inequality whose main terms cancel trivially.

The normalization is by the exact joined mass `2 * area U`.  The source
coefficient is `128 * m ^ 2 * β ^ 2`, and the actual normalized left-row
residual enters with coefficient two.  No boundary residual is set to zero.
The final corollary merely inserts its proved mean-excess/oscillation
decomposition.  These are fixed-cell estimates, not a completed Moser
iteration, a changing-cell statistical estimate, or a physical response law.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- The zeroth shifted moment is the exact joined mass, including the doubled
boundary weights and both cell copies. -/
theorem joinedShiftPowerMoment_zero (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) :
    joinedShiftPowerMoment U 0 b f = 2 * area U := by
  simpa [joinedShiftPowerMoment] using total_joinedWeight U

/-- Weighted Cauchy--Schwarz for the first two shifted moments on the literal
joined cell. -/
theorem joinedShiftPowerMoment_one_sq_le_two_area_mul_two
    (U : Rect) {b : ℝ} (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    joinedShiftPowerMoment U 1 b f ^ 2 ≤
      (2 * area U) * joinedShiftPowerMoment U 2 b f := by
  let w : JoinedVertex U → ℝ := joinedWeight U
  let v : JoinedVertex U → ℝ := fun x => shift b (f x)
  have hw (x : JoinedVertex U) : 0 ≤ w x := (joinedWeight_pos U x).le
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun x : JoinedVertex U => Real.sqrt (w x) * v x)
    (fun x : JoinedVertex U => Real.sqrt (w x))
  have hleft :
      (∑ x : JoinedVertex U, (Real.sqrt (w x) * v x) * Real.sqrt (w x)) =
        joinedShiftPowerMoment U 1 b f := by
    unfold joinedShiftPowerMoment
    apply Finset.sum_congr rfl
    intro x _
    rw [pow_one]
    calc
      (Real.sqrt (w x) * v x) * Real.sqrt (w x) =
          (Real.sqrt (w x) * Real.sqrt (w x)) * v x := by ring
      _ = w x * v x := by rw [Real.mul_self_sqrt (hw x)]
      _ = joinedWeight U x * shift b (f x) := rfl
  have hsecond :
      (∑ x : JoinedVertex U, (Real.sqrt (w x) * v x) ^ 2) =
        joinedShiftPowerMoment U 2 b f := by
    unfold joinedShiftPowerMoment
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have hweight :
      (∑ x : JoinedVertex U, Real.sqrt (w x) ^ 2) = 2 * area U := by
    simp_rw [Real.sq_sqrt (hw _)]
    exact total_joinedWeight U
  rw [hleft, hsecond, hweight] at hcs
  have hM1 : 0 ≤ joinedShiftPowerMoment U 1 b f := by
    unfold joinedShiftPowerMoment
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (joinedWeight_pos U x).le (pow_nonneg (shift_nonneg hb _) _)
  have hM2 : 0 ≤ joinedShiftPowerMoment U 2 b f := by
    unfold joinedShiftPowerMoment
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (joinedWeight_pos U x).le (pow_nonneg (shift_nonneg hb _) _)
  have hW : 0 ≤ 2 * area U := mul_nonneg (by norm_num) (area_pos U).le
  have hsquare := pow_le_pow_left₀ hM1 hcs 2
  calc
    joinedShiftPowerMoment U 1 b f ^ 2 ≤
        (Real.sqrt (joinedShiftPowerMoment U 2 b f) *
          Real.sqrt (2 * area U)) ^ 2 := hsquare
    _ = (2 * area U) * joinedShiftPowerMoment U 2 b f := by
      rw [mul_pow, Real.sq_sqrt hM2, Real.sq_sqrt hW]
      ring

/-- **Initial normalized Moser estimate on the actual joined cell.**  The
first shifted moment is not bounded independently: its baseline deviation is
controlled quadratically by the same source-plus-residual budget that bounds
the weighted variance.  This produces the displayed closed bound for the
normalized second moment. -/
theorem normalized_joinedShiftPowerMoment_two_le_base_add_source_residual
    (U : Rect) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv 1 b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U 1 b f B) :
    (2 * area U)⁻¹ * joinedShiftPowerMoment U 2 b f ≤
      (b + Real.sqrt (128 * (U.m : ℝ) ^ 2 * β ^ 2 +
        2 * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x)))) ^ 2 := by
  let W : ℝ := 2 * area U
  let M1 : ℝ := joinedShiftPowerMoment U 1 b f
  let M2 : ℝ := joinedShiftPowerMoment U 2 b f
  let R : ℝ := joinedNormalizedLeftRowMoment U
    (fun x => shiftPowerDefect 1 b (f x))
  let C : ℝ := 128 * (U.m : ℝ) ^ 2 * β ^ 2 + 2 * R
  have hW : 0 < W := mul_pos (by norm_num) (area_pos U)
  have hR : 0 ≤ R := by
    dsimp [R, joinedNormalizedLeftRowMoment, joinedLeftRowMoment]
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (coordWeight_pos j).le (sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hzero : orderedDirichletEnergy (joinedConductance U)
      (fun x => shift b (f x) ^ 0) = 0 := by
    simp [orderedDirichletEnergy]
  have hrec := joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual
    U 0 hb f B hB hqjoin
  rw [hzero, joinedShiftPowerMoment_zero] at hrec
  have hbase : M2 ≤ 2 * b * M1 - W * b ^ 2 + W * C := by
    dsimp [M1, M2, W, C, R]
    convert hrec using 1 <;> ring
  have hcauchy : M1 ^ 2 ≤ W * M2 := by
    exact joinedShiftPowerMoment_one_sq_le_two_area_mul_two U hb f
  have hbaseW := mul_le_mul_of_nonneg_left hbase hW.le
  have hdev : (M1 - W * b) ^ 2 ≤ W ^ 2 * C := by
    nlinarith
  have hdev_abs : |M1 - W * b| ≤ W * Real.sqrt C := by
    have hsqrt := Real.sqrt_le_sqrt hdev
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg W),
      Real.sqrt_sq hW.le] at hsqrt
    exact hsqrt
  have hdev_upper : M1 - W * b ≤ W * Real.sqrt C :=
    (le_abs_self _).trans hdev_abs
  have hscaled := mul_le_mul_of_nonneg_left hdev_upper
    (show 0 ≤ 2 * b by positivity)
  have hsqrtC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hM2 : M2 ≤ W * (b + Real.sqrt C) ^ 2 := by
    apply hbase.trans
    nlinarith
  calc
    (2 * area U)⁻¹ * joinedShiftPowerMoment U 2 b f = W⁻¹ * M2 := rfl
    _ ≤ W⁻¹ * (W * (b + Real.sqrt C) ^ 2) :=
      mul_le_mul_of_nonneg_left hM2 (inv_nonneg.mpr hW.le)
    _ = (b + Real.sqrt C) ^ 2 := by field_simp
    _ = (b + Real.sqrt (128 * (U.m : ℝ) ^ 2 * β ^ 2 +
        2 * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect 1 b (f x)))) ^ 2 := rfl

/-- The same initial estimate with the actual boundary residual separated into
its squared mean excess and coordinate-weighted ordered-pair oscillation. -/
theorem normalized_joinedShiftPowerMoment_two_le_base_add_source_meanExcess_oscillation
    (U : Rect) {b β : ℝ} (hb : 0 < b)
    (f : JoinedVertex U → ℝ) (B : Bool × Edge U → ℝ)
    (hB : ∀ z, |B z| ≤ β)
    (hqjoin :
      -∑ x, joinedWeight U x * phiDeriv 1 b (f x) *
        generatorIncrement (joinedGenerator U) f x =
          bondDerivativeSource U 1 b f B) :
    (2 * area U)⁻¹ * joinedShiftPowerMoment U 2 b f ≤
      (b + Real.sqrt (128 * (U.m : ℝ) ^ 2 * β ^ 2 +
        2 * ((joinedNormalizedLeftRowShiftMoment U 1 b f - b) ^ 2 +
          (2 * (U.n : ℝ) ^ 2)⁻¹ * joinedLeftRowOscillation U b f))) ^ 2 := by
  rw [← joinedNormalizedLeftRowMoment_shiftPowerDefect_one_eq_meanExcess_sq_add_oscillation]
  exact normalized_joinedShiftPowerMoment_two_le_base_add_source_residual
    U hb f B hB hqjoin

#print axioms joinedShiftPowerMoment_zero
#print axioms joinedShiftPowerMoment_one_sq_le_two_area_mul_two
#print axioms normalized_joinedShiftPowerMoment_two_le_base_add_source_residual
#print axioms normalized_joinedShiftPowerMoment_two_le_base_add_source_meanExcess_oscillation

end

end SquareIce.CellGrid.Rect
