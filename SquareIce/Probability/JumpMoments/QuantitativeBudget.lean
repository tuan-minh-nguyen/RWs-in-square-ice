/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.JumpMoments.QuarticStatistics
import Mathlib.NumberTheory.ZetaValues

/-!
# Explicit pointwise and tail budgets for changing-field fourth jumps

The earlier quartic changing-field theorem proves summability of the native
normalized fourth-jump errors, but leaves their quantitative majorant inside
the proof.  This module exports that majorant and gives it a numerical tail
bound.  With `b n = N n ^ 2 * sCell n ^ 2 / 2 ^ n`, the radius and amplitude
input implies
`b n ≤ (Cradius / radiusC ^ k) / (n+1) ^ k`.  For `2 ≤ k`, the shifted series
is bounded by the explicit Basel tail

`π² / 6 - ∑ i in range j, 1 / (i+1)²`.

Consequently the literal changing-field annealed corrected fourth-jump errors
have a summable tail after every cutoff `j`, bounded by
`16*m*K*Cscale*(Cradius/radiusC^k)` times that Basel tail.  The total bound is
the special case `j=0`.  All sharp cell-moment, amplitude-comparison, radius
and amplitude-growth hypotheses remain explicit.  No quenched pathwise tail,
new cell statistics, bracket theorem, tightness or invariance principle is
asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

set_option maxHeartbeats 800000

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The part of the Basel series remaining after discarding its first `j`
positive-integer terms.  This is a total numerical budget, independent of the
cell data. -/
noncomputable def paperQjumpQuarticTailBudget (j : ℕ) : ℝ :=
  Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range j, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2

/-- The pointwise quartic-scale majorant already implicit in the proof of
`summable_paperQjumpQuarticScaleTerm_of_radius_decay`, now retained as a
usable inequality. -/
theorem paperQjumpQuarticScaleTerm_le_pseries
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (n : ℕ) :
    (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n ≤
      (Cradius / radiusC ^ k) / ((n + 1 : ℕ) : ℝ) ^ k := by
  rw [Nat.cast_add, Nat.cast_one]
  exact paperQjumpScaleTerm_le_pseries N sCell Cradius radiusC k 1
    hCradius hradiusC hsCell hradius hqsize n

private theorem summable_shifted_one_div_nat_add_one_sq (j : ℕ) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
    (j + 1)).2 hasSum_zeta_two.summable
  apply h.congr
  intro n
  congr 3

private theorem tsum_shifted_one_div_nat_add_one_sq (j : ℕ) :
    (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
      paperQjumpQuarticTailBudget j := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add (j + 1)
  rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ'] at h
  have hsum : (∑ i ∈ Finset.range j,
        (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) +
      (∑' n : ℕ, (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2) =
        Real.pi ^ 2 / 6 := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  unfold paperQjumpQuarticTailBudget
  linarith

private theorem one_div_pow_le_one_div_sq {k : ℕ} (hk : 2 ≤ k) (x : ℝ)
    (hx : 1 ≤ x) : 1 / x ^ k ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  exact one_div_le_one_div_of_le (pow_pos hx0 2) (pow_le_pow_right₀ hx hk)

/-- A shifted power bound with exponent at least two suffices for
the explicit Basel bound on the remaining sum. -/
theorem summable_and_tsum_qjump_tail_of_pseries {f : ℕ → ℝ} {K : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hK : 0 ≤ K) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, f n ≤ K / ((n + 1 : ℕ) : ℝ) ^ k) (j : ℕ) :
    Summable (fun n => f (n + j)) ∧
      (∑' n, f (n + j)) ≤ K * paperQjumpQuarticTailBudget j := by
  refine summable_and_tsum_le_of_mul (g := fun n => (1 : ℝ) / ((n + j + 1 : ℕ) : ℝ) ^ 2)
    hK (fun n => hf (n + j)) ?_
    ⟨summable_shifted_one_div_nat_add_one_sq j, (tsum_shifted_one_div_nat_add_one_sq j).le⟩
  intro n
  refine (h (n + j)).trans ?_
  have hx : (1 : ℝ) ≤ ((n + j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + j + 1 by omega)
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (one_div_pow_le_one_div_sq hk _ hx) hK

/-- **Explicit tail summability and numerical budget for the reduced quartic
scale series.**  The bound is genuinely cutoff-dependent: the subtracted
finite sum is the already consumed part of the Basel series. -/
theorem summable_and_tsum_paperQjumpQuarticScaleTerm_tail_le
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n : ℕ => (N (n + j) : ℝ) ^ 2 * sCell (n + j) ^ 2 /
      (2 : ℝ) ^ (n + j)) ∧
    (∑' n : ℕ, (N (n + j) : ℝ) ^ 2 * sCell (n + j) ^ 2 /
      (2 : ℝ) ^ (n + j)) ≤
        (Cradius / radiusC ^ k) * paperQjumpQuarticTailBudget j := by
  exact summable_and_tsum_qjump_tail_of_pseries
    (f := fun n => N n ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n)
    (K := Cradius / radiusC ^ k) hk (by positivity) (fun _ => by positivity)
    (paperQjumpQuarticScaleTerm_le_pseries
      N sCell Cradius radiusC k hCradius hradiusC hsCell hradius hqsize) j

/-- Total quartic scale budget, the `j=0` special case of the tail theorem. -/
theorem summable_and_tsum_paperQjumpQuarticScaleTerm_le_pi_sq
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (fun n => (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) ∧
    (∑' n, (N n : ℝ) ^ 2 * sCell n ^ 2 / (2 : ℝ) ^ n) ≤
      (Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6) := by
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero] using
    summable_and_tsum_paperQjumpQuarticScaleTerm_tail_le
      N sCell Cradius radiusC k hk hCradius hradiusC hsCell hradius hqsize 0

/-- **Quantitative changing-field fourth-jump tail.**  The process,

cell data, mass, coefficient fields and physical scale are the literal native
ones at index `n+j`; in particular the denominator remains `2^(n+j)`, not a
restarted dyadic clock.  The two scalar fourth-moment hypotheses and the
scale comparison are unchanged from the earlier quartic reduction. -/
theorem summable_and_tsum_dyadicChangingFieldError_tail_le_quarticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) *
        paperQjumpQuarticTailBudget j) := by
  have hCs := nonnegative_cscale_of_compare (hs 0) (hcompare 0)
  exact summable_and_tsum_le_of_mul (K := 16 * m * K * Cscale)
    (g := fun n => N (n + j) ^ 2 * sCell (n + j) ^ 2 / (2 : ℝ) ^ (n + j)) (by positivity)
    (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg
      D G U ν hν qP qQ start s m (n + j))
    (fun n => dyadicChangingFieldError_le_quarticScale
      D G U ν hν qP qQ start N sCell s hK hm hs hsharpP hsharpQ hcompare (n + j))
    (summable_and_tsum_paperQjumpQuarticScaleTerm_tail_le
      N sCell Cradius radiusC k hk hCradius hradiusC hsCell hradius hqsize j)

/-- Total actual annealed changing-field fourth-jump budget with no remaining
infinite scale sum on the right-hand side. -/
theorem summable_and_tsum_dyadicChangingFieldError_le_quarticScale_pi_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (N sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * N n ^ 2 * sCell n ^ 4)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 1)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero] using
    summable_and_tsum_dyadicChangingFieldError_tail_le_quarticScale
      D G U ν hν qP qQ start N sCell s k hk hK hm hCradius hradiusC
      hsCell hs hsharpP hsharpQ hcompare hradius hqsize 0

end
end SquareIce.FullPlaneWalk
