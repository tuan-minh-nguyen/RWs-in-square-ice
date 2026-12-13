import SquareIce.Analysis.JoinedCell.InhomogeneousSobolev

set_option warningAsError true

/-!
# Exponent doubling for a joined cell

We combine the inhomogeneous square Sobolev inequality with the
source-absorption recurrence for a general finite generator. The coefficient
128 and the previous half-power energy are retained in the first estimate.
The shift is at least the side length times the uniform source bound.
No vanishing boundary data are assumed.

The generator hypotheses are precisely the ones in the existing
source-absorption theorem. Their identification for the physical stream
and the iteration to the maximum remain separate obligations.
Source: paper/main.tex, Lemma lem:cell.maximum.
-/

namespace SquareIce.CellGrid.Rect

open scoped BigOperators
open SquareIce.CellMoserConvex

noncomputable section

private lemma shiftedMoment_nonneg_o3 (U : Rect) (n : ℕ) {b : ℝ}
    (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    0 ≤ joinedShiftPowerMoment U n b f := by
  unfold joinedShiftPowerMoment
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (joinedWeight_pos U x).le (pow_nonneg (shift_nonneg hb _) _)

private lemma shiftedMoment_succ_ge_o3 (U : Rect) (n : ℕ) {b : ℝ}
    (hb : 0 < b) (f : JoinedVertex U → ℝ) :
    b ^ 2 * joinedShiftPowerMoment U (2 * n) b f ≤
      joinedShiftPowerMoment U (2 * (n + 1)) b f := by
  unfold joinedShiftPowerMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hle : b ≤ shift b (f x) := by
    unfold shift
    linarith [le_max_right (f x) (0 : ℝ)]
  have hsq : b ^ 2 ≤ shift b (f x) ^ 2 :=
    (sq_le_sq₀ hb.le (shift_nonneg hb _)).mpr hle
  have hm := mul_le_mul_of_nonneg_right hsq
    (mul_nonneg (joinedWeight_pos U x).le
      (pow_nonneg (shift_nonneg hb (f x)) (2 * n)))
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hm

/-- The successor estimate combines the true source-energy recurrence with
the unrestricted-boundary Sobolev estimate. All powers, predecessor energy,
and the coefficient 128 in the energy bound are preserved. -/
theorem joinedMoser_successor_of_generator
    (U : Rect) (hU : U.m = U.n) (n : ℕ) {b β : ℝ} (hb : 0 < b)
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
    joinedShiftPowerMoment U (4 * (n + 1)) b f +
      64 * joinedShiftPowerMoment U (2 * (n + 1)) b f *
        ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        orderedDirichletEnergy (joinedConductance U)
          (fun x => shift b (f x) ^ n) ≤
      2 * (U.m : ℝ)⁻¹ ^ 2 * joinedShiftPowerMoment U (2 * (n + 1)) b f ^ 2 +
      2048 * joinedShiftPowerMoment U (2 * (n + 1)) b f *
        ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        joinedShiftPowerMoment U (2 * n) b f := by
  have he := bondHalfPowerSum_succ_add_four_source_sq_mul_halfPower_le_of_generator
    U n hb L hL hrow hcol f B hB hbond hqjoin
  have hl := bondShiftLowerMoment_le_eight_joinedShiftPowerMoment U (n + 1) b f
  rw [Nat.add_sub_cancel] at hl
  have hcoef : 0 ≤ 8 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 := by positivity
  have hr := he.trans (mul_le_mul_of_nonneg_left hl hcoef)
  have hE : orderedDirichletEnergy (joinedConductance U)
        (fun x => shift b (f x) ^ (n + 1)) +
      4 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        orderedDirichletEnergy (joinedConductance U) (fun x => shift b (f x) ^ n) ≤
      128 * ((n + 1 : ℕ) : ℝ) ^ 2 * β ^ 2 *
        joinedShiftPowerMoment U (2 * n) b f := by
    rw [orderedDirichletEnergy_joined_halfPower,
      orderedDirichletEnergy_joined_halfPower]
    nlinarith only [hr]
  have hs := joinedShiftPowerMoment_four_mul_le U hU (n + 1) b f
  have hM := shiftedMoment_nonneg_o3 U (2 * (n + 1)) hb f
  have h := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 16 * joinedShiftPowerMoment U (2 * (n + 1)) b f by positivity)
  nlinarith only [h, hs]

/-- With the manuscript's admissible shift, the normalized moment of
order four times the half-power is bounded by a constant times the square
of the normalized moment of order twice the half-power. We state the
inequality after multiplication by the exact joined mass, avoiding any
choice of real-root conventions. -/
theorem joinedMoser_doubling_of_generator
    (U : Rect) (hU : U.m = U.n) (n : ℕ) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (hshift : (U.m : ℝ) * β ≤ b)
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
    2 * area U * joinedShiftPowerMoment U (4 * (n + 1)) b f ≤
      (4 + 4096 * ((n + 1 : ℕ) : ℝ) ^ 2) *
        joinedShiftPowerMoment U (2 * (n + 1)) b f ^ 2 := by
  have h := joinedMoser_successor_of_generator U hU n hb L hL hrow hcol
    f B hB hbond hqjoin
  let r : ℝ := U.m
  let A := joinedShiftPowerMoment U (2 * (n + 1)) b f
  let C := joinedShiftPowerMoment U (2 * n) b f
  let E := orderedDirichletEnergy (joinedConductance U)
    (fun x => shift b (f x) ^ n)
  let K : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  let V := joinedShiftPowerMoment U (4 * (n + 1)) b f
  have hr : 0 < r := Nat.cast_pos.mpr U.hm
  have hA : 0 ≤ A := shiftedMoment_nonneg_o3 U _ hb f
  have hC : 0 ≤ C := shiftedMoment_nonneg_o3 U _ hb f
  have hK : 0 ≤ K := sq_nonneg _
  have hE : 0 ≤ E := by
    dsimp [E]
    rw [orderedDirichletEnergy_joined_halfPower]
    exact mul_nonneg (by norm_num) (bondHalfPowerSum_nonneg U n b f)
  change V + 64 * A * K * β ^ 2 * E ≤
    2 * r⁻¹ ^ 2 * A ^ 2 + 2048 * A * K * β ^ 2 * C at h
  have hdrop : V ≤ 2 * r⁻¹ ^ 2 * A ^ 2 + 2048 * A * K * β ^ 2 * C :=
    (le_add_of_nonneg_right (by positivity :
      0 ≤ 64 * A * K * β ^ 2 * E)).trans h
  have hsq : r ^ 2 * β ^ 2 ≤ b ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hr.le hβ) hb.le).mpr hshift
  have hsource : r ^ 2 * β ^ 2 * C ≤ A :=
    (mul_le_mul_of_nonneg_right hsq hC).trans
      (shiftedMoment_succ_ge_o3 U n hb f)
  have hsource' := mul_le_mul_of_nonneg_left hsource
    (show 0 ≤ 2048 * A * K by positivity)
  have hnorm := mul_le_mul_of_nonneg_left hdrop (sq_nonneg r)
  have hinv : r ^ 2 * r⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  have hnorm' : r ^ 2 * V ≤ 2 * A ^ 2 + 2048 * A * K * A := by
    calc
      r ^ 2 * V ≤ r ^ 2 * (2 * r⁻¹ ^ 2 * A ^ 2 +
          2048 * A * K * β ^ 2 * C) := hnorm
      _ = 2 * A ^ 2 + 2048 * A * K * (r ^ 2 * β ^ 2 * C) := by
        rw [mul_add]
        calc
          _ = 2 * (r ^ 2 * r⁻¹ ^ 2) * A ^ 2 +
              2048 * A * K * (r ^ 2 * β ^ 2 * C) := by ring
          _ = _ := by rw [hinv]; ring
      _ ≤ _ := add_le_add (le_refl _) hsource'
  have harea : area U = r ^ 2 := by
    unfold area
    rw [← hU]
    ring
  rw [harea]
  change 2 * r ^ 2 * V ≤ (4 + 4096 * K) * A ^ 2
  nlinarith only [hnorm']

end

end SquareIce.CellGrid.Rect
