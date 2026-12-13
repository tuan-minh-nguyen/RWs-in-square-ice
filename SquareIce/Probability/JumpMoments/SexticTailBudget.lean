/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.JumpMoments.QuantitativeBudget

/-!
# Quantitative sextic fourth-jump tails and the radius threshold

This file exports the sextic counterpart of the explicit quartic tail budget.
The cell-moment hypothesis is the older native `K*r²*sCell⁸` estimate, so the
scale term is exactly `r²*sCell⁶/2^n`.  Paper radius decay with exponent
`2*(k+3)` and linearly growing squared amplitude gives a shifted p-series
majorant and a Basel bound for every tail.  The same bound applies to the
literal changing-field annealed corrected fourth-jump errors.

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

/-- At the native sextic normalization, radius decay and amplitude growth
give a pointwise shifted p-series bound.  No cell-moment substitution is made
in this scale-only statement. -/
theorem paperQjumpSexticScaleTerm_le_pseries
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (n : ℕ) :
    N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n ≤
      (Cradius / radiusC ^ k) / ((n + 1 : ℕ) : ℝ) ^ k := by
  rw [Nat.cast_add, Nat.cast_one]
  exact paperQjumpScaleTerm_le_pseries N sCell Cradius radiusC k 3
    hCradius hradiusC hsCell hradius hqsize n

/-- **Quantitative sextic scale tail.**  The dyadic denominator stays at
`2^(n+j)` and the subtracted finite Basel sum retains exactly the consumed
part of the majorant. -/
theorem summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
    (N : ℕ → ℝ) (sCell : ℕ → ℝ) (Cradius radiusC : ℝ) (k : ℕ)
    (hk : 2 ≤ k) (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n)
    (hradius : ∀ n, (N n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n : ℕ => N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) ∧
    (∑' n : ℕ, N (n + j) ^ 2 * sCell (n + j) ^ 6 /
      (2 : ℝ) ^ (n + j)) ≤
        (Cradius / radiusC ^ k) * paperQjumpQuarticTailBudget j := by
  exact summable_and_tsum_qjump_tail_of_pseries
    (f := fun n => N n ^ 2 * sCell n ^ 6 / (2 : ℝ) ^ n)
    (K := Cradius / radiusC ^ k) hk (by positivity) (fun _ => by positivity)
    (paperQjumpSexticScaleTerm_le_pseries
      N sCell Cradius radiusC k hCradius hradiusC hsCell hradius hqsize) j

/-- Quantitative tail of the literal annealed changing-field fourth-jump
error, controlled by the sextic scale series and its explicit Basel budget. -/
theorem summable_and_tsum_dyadicChangingFieldError_tail_le_sexticScale
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (r n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) (j : ℕ) :
    Summable (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m (n + j)) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) *
        paperQjumpQuarticTailBudget j) := by
  have hCs := nonnegative_cscale_of_compare (hs 0) (hcompare 0)
  exact summable_and_tsum_le_of_mul (K := 16 * m * K * Cscale)
    (g := fun n => r (n + j) ^ 2 * sCell (n + j) ^ 6 / (2 : ℝ) ^ (n + j)) (by positivity)
    (fun n => dyadicChangingFieldCoordinateCorrectedFourthJumpError_nonneg
      D G U ν hν qP qQ start s m (n + j))
    (fun n => dyadicChangingFieldError_le_sexticScale
      D G U ν hν qP qQ start r sCell s hK hm hs hsharpP hsharpQ hcompare (n + j))
    (summable_and_tsum_paperQjumpSexticScaleTerm_tail_le
      r sCell Cradius radiusC k hk hCradius hradiusC hsCell hradius hqsize j)

/-- Total sextic changing-field fourth-jump budget, with no remaining
infinite scale sum on the right-hand side. -/
theorem summable_and_tsum_dyadicChangingFieldError_le_sexticScale_pi_sq
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (U : ℕ → CellGrid.Rect) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (qP qQ : ℕ → EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (r sCell s : ℕ → ℝ) {K Cscale Cradius radiusC m : ℝ}
    (k : ℕ) (hk : 2 ≤ k) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hCradius : 0 ≤ Cradius) (hradiusC : 0 < radiusC)
    (hsCell : ∀ n, 0 < sCell n) (hs : ∀ n, 0 < s n)
    (hsharpP : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      0 (qP n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hsharpQ : ∀ n, coordinateFourthCellMoment D (G n) (U n) (ν n) (hν n)
      1 (qQ n) ≤ K * r n ^ 2 * sCell n ^ 8)
    (hcompare : ∀ n, sCell n ^ 2 ≤ Cscale * s n ^ 2)
    (hradius : ∀ n, (r n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
      Cradius * (sCell n ^ (2 * (k + 3)))⁻¹)
    (hqsize : ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2) :
    Summable (dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m) ∧
    (∑' n, dyadicChangingFieldCoordinateCorrectedFourthJumpError
      D G U ν hν qP qQ start s m n) ≤
      16 * m * K * Cscale * ((Cradius / radiusC ^ k) * (Real.pi ^ 2 / 6)) := by
  simpa only [Nat.add_zero, paperQjumpQuarticTailBudget, Finset.range_zero,
    Finset.sum_empty, sub_zero] using
    summable_and_tsum_dyadicChangingFieldError_tail_le_sexticScale
      D G U ν hν qP qQ start r sCell s k hk hK hm hCradius hradiusC
      hsCell hs hsharpP hsharpQ hcompare hradius hqsize 0

end
end SquareIce.FullPlaneWalk
