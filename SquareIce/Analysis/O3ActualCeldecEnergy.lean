import SquareIce.Analysis.O3ActualFineCellContraction
import SquareIce.Analysis.O3ScaleSelection

/-!
# Expected-energy monotonicity for the actual fixed-cutoff cell family

The exact nonnegative coarse gap and stationarity identify the normalized
expected dual energy at a larger square with a smaller one.  This supplies
`g_m ≤ g_n₀` in `celdec`; no monotonicity hypothesis or replacement law is
introduced.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCeldecEnergy

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem rect_eq_of_sides (U V : Rect)
    (hm : U.m = V.m) (hn : U.n = V.n) : U = V := by
  cases U with
  | mk Um Un Uhm Uhn =>
    cases V with
    | mk Vm Vn Vhm Vhn =>
      dsimp only at hm hn
      cases hm
      cases hn
      rfl

/-- Normalized expected dual energy of the literal cumulative field on one
square cell. -/
noncomputable def actualCumulativeExpectedDualEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ a, dualCellEnergy U
    (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut) U a)
    ν hν (datumDiagonalScale t (pair p p)) ∂law D

/-- Exact subadditivity after stationarity: a tiled square has no larger
expected normalized dual energy than its common small-cell value. -/
theorem actualCumulativeExpectedDualEnergy_large_le_small
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    actualCumulativeExpectedDualEnergy D hfinite Ncut
      (largeSquare N r hN hr) ν hν t p ≤
    actualCumulativeExpectedDualEnergy D hfinite Ncut (smallSquare r hr) ν hν t p := by
  let F := cumulativeAugmentedFaceField D hfinite Ncut
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let P := datumDiagonalScale t (pair p p)
  let g := anchoredAugmentedCellFaceData F U
  let gm := actualCumulativeExpectedDualEnergy D hfinite Ncut Q ν hν t p
  have hstats := actualCumulative_nestedContraction_statistics
    D hfinite Ncut N r hN hr ν hν t p
  dsimp only at hstats
  obtain ⟨hElocal, hstat, hglobalInt, _hE2, _hM2⟩ := hstats
  have hstat' : ∀ q : Fin N × Fin N,
      (∫ a, dualCellEnergy Q (restrictTileFace N r hN hr q (g a)) ν hν P ∂law D) = gm := by
    intro q
    exact hstat q
  have hD := integral_tileCoarseGap_eq_of_stationary N r hN hr (law D) g ν hν P gm
    hElocal hstat' hglobalInt
  have hnon : 0 ≤ ∫ a, tileCoarseGap N r hN hr (g a) ν hν P ∂law D :=
    integral_nonneg fun a => tileCoarseGap_nonneg N r hN hr (g a) ν hν P
  change (∫ a, dualCellEnergy U (g a) ν hν P ∂law D) ≤ gm
  change (∫ a, tileCoarseGap N r hN hr (g a) ν hν P ∂law D) =
    gm - ∫ a, dualCellEnergy U (g a) ν hν P ∂law D at hD
  linarith

/-- In particular, triadic expected energies are monotone along the exact
predecessor chain used by `celdec`. -/
theorem actualCumulativeExpectedDualEnergy_pow_le_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut n₀ n : ℕ) (hn : n₀ ≤ n)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    actualCumulativeExpectedDualEnergy D hfinite Ncut
      (smallSquare (3 ^ n) (pow_pos (by norm_num : 0 < 3) n)) ν hν t p ≤
    actualCumulativeExpectedDualEnergy D hfinite Ncut
      (smallSquare (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) n₀)) ν hν t p := by
  let d := n - n₀
  have hd : n₀ + d = n := by dsimp only [d]; omega
  have hpow : (3 : ℕ) ^ d * 3 ^ n₀ = 3 ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hU : largeSquare (3 ^ d) (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) d)
      (pow_pos (by norm_num : 0 < 3) n₀) =
      smallSquare (3 ^ n) (pow_pos (by norm_num : 0 < 3) n) := by
    apply rect_eq_of_sides <;> exact hpow
  have h := actualCumulativeExpectedDualEnergy_large_le_small
    D hfinite Ncut (3 ^ d) (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) d)
      (pow_pos (by norm_num : 0 < 3) n₀) ν hν t p
  have henergy := congrArg
    (fun U : Rect => actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p) hU
  exact henergy.symm.le.trans h

end

end SquareIce.ComponentBandBridge.O3ActualCeldecEnergy
