/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.CellJoinedBoundaryResidualRecursion

/-!
# Row normalization of the common-boundary shifted residual

The left-boundary residual in `CellJoinedBoundaryResidualRecursion` is a
moment over the whole joined cell of a function constant on each horizontal
row. This module reduces it exactly to the `n + 1` left-row values. The two
copies, including the doubled masses on identified boundary vertices, give the
factor `2 * m`; division by the vertical coordinate mass `n` gives the actual
row-normalized residual. No boundary value is set to zero.

For shifted defects we also retain the exact lower-power and baseline terms.
Finally, at exponent one, a strictly positive joined field has an explicit
native bond source, namely its joined gradient. This supplies a nonconstant
source client for the normalized recurrence and a precise obstruction to
removing its residual.

These are fixed-cell identities and estimates, not a Moser iteration,
changing-cell statistical estimate, or proof that the physical source has any
prescribed smallness.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

/-- The coordinate-weighted second moment of the identified left value in each
horizontal row. Unlike `joinedLeftBoundaryMoment`, this sum has only `n + 1`
terms and no horizontal vertex sum. -/
def joinedLeftRowMoment (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ j : Fin (U.n + 1), coordWeight U.n j * (f (Sum.inl (0, j))) ^ 2

/-- The left-row second moment normalized by the exact vertical coordinate
mass `n`. The total left-extension mass is `2 * area U = 2 * m * n`. -/
def joinedNormalizedLeftRowMoment (U : Rect) (f : JoinedVertex U → ℝ) : ℝ :=
  (U.n : ℝ)⁻¹ * joinedLeftRowMoment U f

private def leftRowField (U : Rect) (f : JoinedVertex U → ℝ) : Vertex U → ℝ :=
  fun x => f (Sum.inl (0, x.2))

private lemma leftAnchor_eq_pairToJoined_leftRowField (U : Rect)
    (f : JoinedVertex U → ℝ) :
    joinedLeftAnchor U f =
      pairToJoined U (leftRowField U f) (leftRowField U f) := by
  funext z
  cases z <;> rfl

private lemma vertexSq_leftRowField (U : Rect) (f : JoinedVertex U → ℝ) :
    FiniteCell.Response.Grid.vertexSq U (leftRowField U f) =
      (U.m : ℝ) * joinedLeftRowMoment U f := by
  classical
  unfold FiniteCell.Response.Grid.vertexSq joinedLeftRowMoment
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
        vertexWeight U (i, j) * leftRowField U f (i, j) *
          leftRowField U f (i, j)) =
        ∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
          (coordWeight U.n j * (f (Sum.inl (0, j))) ^ 2) *
            coordWeight U.m i := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [vertexWeight, leftRowField]
      ring
    _ = ∑ j : Fin (U.n + 1),
        (coordWeight U.n j * (f (Sum.inl (0, j))) ^ 2) *
          ∑ i : Fin (U.m + 1), coordWeight U.m i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = (U.m : ℝ) * ∑ j : Fin (U.n + 1),
        coordWeight U.n j * (f (Sum.inl (0, j))) ^ 2 := by
      simp_rw [coordWeight_sum U.hm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Exact reduction of the full joined left-extension moment to its `n + 1`
row values. The factor two includes both adjoint copies and their doubled
common-boundary masses. -/
theorem joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment (U : Rect)
    (f : JoinedVertex U → ℝ) :
    joinedLeftBoundaryMoment U f =
      2 * (U.m : ℝ) * joinedLeftRowMoment U f := by
  have hagree : BoundaryAgree U (leftRowField U f) (leftRowField U f) := by
    intro x _
    rfl
  unfold joinedLeftBoundaryMoment
  rw [leftAnchor_eq_pairToJoined_leftRowField,
    orderedVertexMoment_pairToJoined_eq_two_vertexSq U _ _ hagree,
    vertexSq_leftRowField]
  ring

/-- Exact normalization by the total mass `2 * area U` of the constant-row
extension. -/
theorem joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment
    (U : Rect) (f : JoinedVertex U → ℝ) :
    joinedLeftBoundaryMoment U f =
      2 * area U * joinedNormalizedLeftRowMoment U f := by
  rw [joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment]
  unfold joinedNormalizedLeftRowMoment area
  have hn : (U.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt U.hn)
  field_simp

/-- The raw coordinate-weighted shifted `q`-moment on the identified left
rows. Unlike `joinedLeftRowMoment`, this does not square the shifted power. -/
def joinedLeftRowShiftMoment (U : Rect) (q : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) : ℝ :=
  ∑ j : Fin (U.n + 1), coordWeight U.n j * shift b (f (Sum.inl (0, j))) ^ q

/-- Exact shifted-defect expansion on the `n + 1` identified left rows. The
last term uses `∑ j, coordWeight U.n j = n`; no positive-boundary or
zero-defect assumption occurs. -/
theorem joinedLeftRowMoment_shiftPowerDefect (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) :
    joinedLeftRowMoment U (fun x => shiftPowerDefect n b (f x)) =
      joinedLeftRowShiftMoment U (2 * n) b f -
        2 * b ^ n * joinedLeftRowShiftMoment U n b f +
        (U.n : ℝ) * b ^ (2 * n) := by
  classical
  unfold joinedLeftRowMoment joinedLeftRowShiftMoment shiftPowerDefect
  calc
    (∑ j : Fin (U.n + 1), coordWeight U.n j *
        (shift b (f (Sum.inl (0, j))) ^ n - b ^ n) ^ 2) =
        (∑ j : Fin (U.n + 1), coordWeight U.n j *
          shift b (f (Sum.inl (0, j))) ^ (2 * n)) -
        (∑ j : Fin (U.n + 1), 2 * b ^ n *
          (coordWeight U.n j * shift b (f (Sum.inl (0, j))) ^ n)) +
        (∑ j : Fin (U.n + 1), coordWeight U.n j * b ^ (2 * n)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [show 2 * n = n * 2 by omega, pow_mul]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, coordWeight_sum U.hn]

/-- The full left-boundary shifted residual, with both shifted row moments and
its unavoidable positive baseline contribution made explicit. -/
theorem joinedLeftBoundaryMoment_shiftPowerDefect (U : Rect) (n : ℕ) (b : ℝ)
    (f : JoinedVertex U → ℝ) :
    joinedLeftBoundaryMoment U (fun x => shiftPowerDefect n b (f x)) =
      2 * (U.m : ℝ) * joinedLeftRowShiftMoment U (2 * n) b f -
        4 * (U.m : ℝ) * b ^ n * joinedLeftRowShiftMoment U n b f +
        2 * area U * b ^ (2 * n) := by
  rw [joinedLeftBoundaryMoment_eq_two_mul_leftRowMoment,
    joinedLeftRowMoment_shiftPowerDefect]
  simp only [area]
  ring

private lemma phi_one_of_positive {b t : ℝ} (ht : 0 < t) :
    phi 1 b t = t ^ 2 ∧ phiDeriv 1 b t = 2 * t := by
  have ht0 : 0 ≤ t := ht.le
  constructor
  · simp [phi, shift_of_nonneg ht0, max_eq_left ht0]
    ring
  · simp [phiDeriv, ht, shift_of_nonneg ht0]

private lemma bondDerivativeSource_one_joinedGradient (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x) :
    bondDerivativeSource U 1 b f
        (fun z => f (copyVertex U z.1 (rightEndpoint U z.2)) -
          f (copyVertex U z.1 (leftEndpoint U z.2))) =
      orderedDirichletEnergy (joinedConductance U) f := by
  rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum]
  unfold bondDerivativeSource bondDirichletSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [(phi_one_of_positive (hf _)).2, (phi_one_of_positive (hf _)).2]
  ring

/-- At exponent one, every strictly positive joined field satisfies the
literal source identity with its joined gradient as bond field. The source
is unchanged by adding a common constant to `f`. -/
theorem joinedGenerator_source_one_of_positive (U : Rect) (b : ℝ)
    (f : JoinedVertex U → ℝ) (hf : ∀ x, 0 < f x) :
    -∑ x, joinedWeight U x * phiDeriv 1 b (f x) *
        generatorIncrement (joinedGenerator U) f x =
      bondDerivativeSource U 1 b f
        (fun z => f (copyVertex U z.1 (rightEndpoint U z.2)) -
          f (copyVertex U z.1 (leftEndpoint U z.2))) := by
  rw [bondDerivativeSource_one_joinedGradient U b f hf]
  have hbreg := weightedBregmanSum_eq_generatorPairing
    (joinedWeight U) (joinedGenerator U)
    (fun x => phi 1 b (f x)) (fun x => phiDeriv 1 b (f x)) f
    (joinedGenerator_row U) (joinedGenerator_col U)
  rw [← hbreg, weightedBregmanSum_offDiag]
  have hpoint (x y : JoinedVertex U) :
      phi 1 b (f y) - phi 1 b (f x) -
          phiDeriv 1 b (f x) * (f y - f x) =
        halfPowerIncrementSq 1 b (f y) (f x) := by
    rw [(phi_one_of_positive (hf _)).1, (phi_one_of_positive (hf _)).1,
      (phi_one_of_positive (hf _)).2]
    simp [halfPowerIncrementSq, shift_of_nonneg (hf _).le]
    ring
  calc
    weightedBregmanSum (joinedWeight U) (offDiag (joinedGenerator U))
        (fun x => phi 1 b (f x)) (fun x => phiDeriv 1 b (f x)) f =
        weightedHalfPowerSum 1 b (joinedWeight U)
          (offDiag (joinedGenerator U)) f := by
      unfold weightedBregmanSum weightedHalfPowerSum
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hpoint]
    _ = 2 * bondHalfPowerSum U 1 b f :=
      weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum U 1 b f
    _ = orderedDirichletEnergy (joinedConductance U) f := by
      rw [orderedDirichletEnergy_joined_eq_two_bondDirichletSum]
      congr 1
      unfold bondHalfPowerSum bondDirichletSum
      apply Finset.sum_congr rfl
      intro z _
      simp [halfPowerIncrementSq, shift_of_nonneg (hf _).le]

/-- Direct shifted successor recurrence with the residual written as four
cell areas times the exact normalized left-row defect moment. The `128`
coefficient, predecessor energy, mixed lower-power term, negative baseline,
adjoint source bound and doubled boundary masses are all retained. -/
theorem joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_normalizedLeftRowResidual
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
        4 * area U * joinedNormalizedLeftRowMoment U
          (fun x => shiftPowerDefect (n + 1) b (f x)) := by
  have h := joinedShiftPowerMoment_two_mul_succ_add_predecessorEnergy_le_vertexMoment_add_leftBoundaryResidual
    U n hb f B hB hqjoin
  rw [joinedLeftBoundaryMoment_eq_two_area_mul_normalizedLeftRowMoment] at h
  convert h using 1
  ring

end

end SquareIce.CellGrid.Rect
