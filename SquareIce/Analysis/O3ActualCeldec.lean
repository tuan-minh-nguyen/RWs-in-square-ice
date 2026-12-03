import SquareIce.Analysis.O3CeldecScalar

/-!
# Actual fixed-cutoff `celdec` estimate on the cumulative field

Fine-cell coarse control is propagated by exact subadditivity.  The flattened
partition supplies the global Poincare estimate from the same local scale
inequality.  The conclusion replaces `g_m` by a proved predecessor bound and
keeps the exact normalized operator moment, geometric/height error and
exceptional-event probability in the `celdecay` form.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCeldec

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCeldecEnergy
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Manuscript-form fixed-cutoff contraction for the literal cumulative
finite-cutoff field.  Only the genuine fine-cell event, normalized error,
nested scale and predecessor inputs remain. -/
theorem actualCumulative_fineCell_celdecay
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (g0 : ℝ)
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / s) * ((M * k : ℕ) : ℝ))
    (hpre : actualCumulativeExpectedDualEnergy D hfinite Ncut
      (smallSquare (M * k) (Nat.mul_pos hM hk)) ν hν t p ≤ g0)
    (herror : (∫ a, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2) :
    let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
    let gn := actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p
    let A := 200 * Real.sqrt (8 * C₀) + 64
    let a := 1600 * Real.sqrt (8 * C₀)
    let δ := ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)
    let d := 4 * A * δ
    let K := 16 + a ^ 2 * C₀ / 2
    let den := K + 1 / 2 - d
    let θ := K / den
    let C := (a ^ 2 / 2 + 16 * A + 32) / den
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U
      (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a) ν hν t‖ ^ 2 ∂law D)
    let Hn := Real.sqrt (∫ a, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      U (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a) ∂law D)
    gn ≤ θ * g0 + C * (ε ^ 2 * ‖p‖ ^ 2) +
      C * (1 + Mn) * ‖p‖ ^ 2 *
        (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
  dsimp only
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
  let gn := actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p
  let gm := actualCumulativeExpectedDualEnergy D hfinite Ncut Q ν hν t p
  let A := 200 * Real.sqrt (8 * C₀) + 64
  let a := 1600 * Real.sqrt (8 * C₀)
  let δ := ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)
  let d := 4 * A * δ
  let K := 16 + a ^ 2 * C₀ / 2
  let den := K + 1 / 2 - d
  let θ := K / den
  let C := (a ^ 2 / 2 + 16 * A + 32) / den
  let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U
    (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a) ν hν t‖ ^ 2 ∂law D)
  let Hn := Real.sqrt (∫ a, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
    U (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk a) ∂law D)
  have hglobalScale := O3CeldecScalar.nested_global_scale_of_local
    N M k hN hM hk ν s C₀ hlocalScale
  have hrec := actualCumulative_fineCellDualEnergy_contraction
    D hfinite Ncut N M k hN hM hk hL hsmall ν hν hs hC₀ ht hts p
      good hgood hAfine hglobalScale hlocalScale herror hd
  dsimp only at hrec
  have hden : 0 < den := by
    have hK : 0 ≤ K := by dsimp only [K, a]; positivity
    dsimp only [den, d, δ, A] at hd ⊢
    nlinarith
  have hρ : 0 ≤ θ := by
    dsimp only [θ]
    exact div_nonneg (by dsimp only [K, a]; positivity) hden.le
  have hδ : 0 ≤ δ := by
    have hL0 : 0 < ((N * (M * k) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hN (Nat.mul_pos hM hk))
    dsimp only [δ]
    positivity
  change gn ≤ θ * g0 + C * (ε ^ 2 * ‖p‖ ^ 2) +
    C * (1 + Mn) * ‖p‖ ^ 2 * (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ))
  change gn ≤ θ * gm + (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) +
    (16 * A * δ * ν⁻¹ * Hn * Mn * ‖p‖ ^ 2 +
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ))) / den at hrec
  exact O3CeldecScalar.celdecay_of_energy_contraction
    hρ hden (by positivity : 0 ≤ A) hδ (inv_nonneg.mpr hν.le)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sq_nonneg ‖p‖)
    (Real.sqrt_nonneg _) (by positivity) hpre rfl hrec

end

end SquareIce.ComponentBandBridge.O3ActualCeldec
