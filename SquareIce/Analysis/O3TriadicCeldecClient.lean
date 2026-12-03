import SquareIce.Analysis.O3TriadicCeldec

/-!
# Cellwise-error client of the actual triadic fixed-cutoff contraction

This is the manuscript-shaped native consumer: a second-moment bound for each
intermediate cell implies the weighted average used by the one-scale proof.
No covariance, independence, or replacement error law is introduced.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3TriadicCeldec.Client

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCeldecEnergy
open SquareIce.ComponentBandBridge.O3ActualCeldec
open SquareIce.ComponentBandBridge.O3TriadicCeldec
open SquareIce.O3CeldecParameters
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The actual triadic `celdec` estimate from the manuscript's cellwise
normalized matrix second-moment bounds at the intermediate scale. -/
theorem actualCumulative_triadic_celdec_of_cellwise_error
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (Ncut n₀ a m n : ℕ) (hn₀a : n₀ ≤ a) (ham : a ≤ m) (hmn : m + b0 C₀ ≤ n)
    (ν : ℝ) (hν : 0 < ν) {s ε : ℝ} (hs : ν ≤ s)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ ω ∈ good, ∀
      (q : Fin (3 ^ (n - m)) × Fin (3 ^ (n - m)))
      (j : Fin (3 ^ (m - a)) × Fin (3 ^ (m - a))) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a))
          (restrictTileFace (3 ^ (m - a)) (3 ^ a)
            (pow_pos (by norm_num : 0 < 3) (m - a))
            (pow_pos (by norm_num : 0 < 3) a) j
            (restrictTileFace (3 ^ (n - m)) (3 ^ (m - a) * 3 ^ a)
              (pow_pos (by norm_num : 0 < 3) (n - m))
              (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
                (pow_pos (by norm_num : 0 < 3) a)) q
              (actualCumulativeFineCell D hfinite Ncut
                (3 ^ (n - m)) (3 ^ (m - a)) (3 ^ a)
                (pow_pos (by norm_num : 0 < 3) (n - m))
                (pow_pos (by norm_num : 0 < 3) (m - a))
                (pow_pos (by norm_num : 0 < 3) a) ω))))
        (datumConstant (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a)))
        (potZero (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a)))
        (solZero (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a))) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hscale : C C₀ * (s / ν) ≤ ((3 ^ (m - a) : ℕ) : ℝ))
    (herror : ∀ q : Fin (3 ^ (n - m)) × Fin (3 ^ (n - m)),
      (∫ ω, ‖normalizedCellCoarse (smallSquare (3 ^ (m - a) * 3 ^ a)
        (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
          (pow_pos (by norm_num : 0 < 3) a)))
        (restrictTileFace (3 ^ (n - m)) (3 ^ (m - a) * 3 ^ a)
          (pow_pos (by norm_num : 0 < 3) (n - m))
          (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
            (pow_pos (by norm_num : 0 < 3) a)) q
          (actualCumulativeFineCell D hfinite Ncut
            (3 ^ (n - m)) (3 ^ (m - a)) (3 ^ a)
            (pow_pos (by norm_num : 0 < 3) (n - m))
            (pow_pos (by norm_num : 0 < 3) (m - a))
            (pow_pos (by norm_num : 0 < 3) a) ω))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) :
    let N := 3 ^ (n - m)
    let M := 3 ^ (m - a)
    let k := 3 ^ a
    let hN : 0 < N := pow_pos (by norm_num : 0 < 3) _
    let hM : 0 < M := pow_pos (by norm_num : 0 < 3) _
    let hk : 0 < k := pow_pos (by norm_num : 0 < 3) _
    let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
    let δ := (((N : ℕ) : ℝ))⁻¹
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U
      (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ν hν t‖ ^ 2 ∂law D)
    let Hn := Real.sqrt (∫ ω, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
      (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ∂law D)
    actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p ≤
      theta C₀ * actualCumulativeExpectedDualEnergy D hfinite Ncut
        (smallSquare (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) n₀)) ν hν t p +
      C C₀ * (ε ^ 2 * ‖p‖ ^ 2) +
      C C₀ * (1 + Mn) * ‖p‖ ^ 2 *
        (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
  apply actualCumulative_triadic_celdec D hfinite hC₀ Ncut n₀ a m n hn₀a ham hmn
    ν hν hs ht hts p good hgood hAfine hscale
  let N := 3 ^ (n - m)
  let M := 3 ^ (m - a)
  let k := 3 ^ a
  have hN : 0 < N := pow_pos (by norm_num : 0 < 3) _
  have hM : 0 < M := pow_pos (by norm_num : 0 < 3) _
  have hk : 0 < k := pow_pos (by norm_num : 0 < 3) _
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let F := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => F.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hInt (q : Fin N × Fin N) : Integrable (fun ω =>
      ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
          (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2) (law D) := by
    exact integrable_anchoredAugmentedCellFaceData_ofFiniteRange D F hrange U
      (fun v => ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q v)
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2)
  change (∫ ω, ∑ q : Fin N × Fin N,
    tileMass N (M * k) hN (Nat.mul_pos hM hk) *
      ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
        (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
          (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω))
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2
  calc
    _ = ∑ q : Fin N × Fin N, tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        (∫ ω, ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_const_mul]
      · intro q _hq
        exact (hInt q).const_mul _
    _ ≤ ∑ q : Fin N × Fin N, tileMass N (M * k) hN (Nat.mul_pos hM hk) * ε ^ 2 := by
      exact Finset.sum_le_sum fun q _hq =>
        mul_le_mul_of_nonneg_left (herror q)
          (tileMass_nonneg N (M * k) hN (Nat.mul_pos hM hk))
    _ = ε ^ 2 := by
      rw [← Finset.sum_mul, sum_tileMass N (M * k) hN (Nat.mul_pos hM hk), one_mul]


end

end SquareIce.ComponentBandBridge.O3TriadicCeldec.Client
