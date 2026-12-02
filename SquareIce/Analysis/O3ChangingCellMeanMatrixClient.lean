/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellMeanMatrix

/-!
# Native nested-recursion client of the changing-cell output

The actual cumulative nested probabilistic contraction supplies the energy
comparison in `O3ChangingCellMeanMatrix`.  The resulting theorem retains its
geometric event, two coarse bounds, nested scale conditions and normalized
tile-error budget.  The only additional statistical inputs are the outer-cell
normalized error and the small-cell initial-energy estimate; both are stated
explicitly rather than hidden in a new structure.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix.Client

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open CumulativeFairResidual CumulativeSameField CumulativeFixedPhaseCeliso
open RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Direct client of the actual nested probabilistic contraction.  The response
uses the old fair mean-cell scale and preserves the exact `K`, geometric `d`
and remainder produced by that contraction. -/
theorem actualCumulative_nestedDualEnergy_changingCell_output
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut₀ Ncut N₀ N M k : ℕ) (hN₀ : 0 < N₀) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 0 < ν) {C₀ εerr : ℝ}
    (hs : ν ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))
    (hC₀ : 0 ≤ C₀) (t : ℝ) (ht : t ≠ 0)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * ((meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν) * ‖WithLp.fst X‖ ^ 2 +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))⁻¹ * ‖WithLp.snd X‖ ^ 2)))
    (hglobalScale : ((M * k : ℕ) : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / (meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))) *
        ((N * (M * k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / (meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))) *
        ((M * k : ℕ) : ℝ))
    (hA : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a)))
        (datumConstant (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M * k) (Nat.mul_pos hM hk))) X) ≤
      C₀ * ((meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν) * ‖WithLp.fst X‖ ^ 2 +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν))⁻¹ * ‖WithLp.snd X‖ ^ 2)))
    (herror : (∫ a, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ εerr ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2)
    {θ ε η : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hε1 : ε < 1) (hη : 0 ≤ η)
    (hρθ : (16 + (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2) /
        (16 + (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2 + 1 / 2 -
          4 * (200 * Real.sqrt (8 * C₀) + 64) *
            (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))) ≤ θ / (1 + ε))
    (hinitial : (∫ a, dualCellEnergy (smallSquare (M * k) (Nat.mul_pos hM hk))
      (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        (smallSquare (M * k) (Nat.mul_pos hM hk)) a) ν hν
        (datumDiagonalScale t (pair p p)) ∂law D) ≤
      meanCellDefect (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν) / 2 + η)
    (hOuter : (∫ a, ‖normalizedCellCoarse (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
      (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a)
        ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) :
    let F := cumulativeAugmentedFaceField D hfinite Ncut
    let M₀ := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν
    let Mnew := fairPhaseMeanCellMatrix D F (Nat.mul_pos hN (Nat.mul_pos hM hk)) ν hν
    let a := 1600 * Real.sqrt (8 * C₀)
    let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
        (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a) ν hν t‖ ^ 2 ∂law D)
    let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
        (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
        Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ)
    let K := 16 + a ^ 2 * C₀ / 2
    let ρ := K / (K + 1 / 2 - d)
    let E := (a ^ 2 / 2 * (εerr ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d)
    meanCellDefect Mnew ≤ θ * meanCellDefect M₀ + 2 * (1 + ε) * (ρ * η + E) -
        2 * (oldScaleCurrentResidual M₀ Mnew) ^ 2 ∧
      |meanCellInverseFlux Mnew - meanCellInverseFlux M₀| ≤
        meanCellInverseFlux M₀ * ε / (1 - ε) := by
  dsimp only
  let F := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D (cumulativeAugmentedFaceField D hfinite Ncut₀) hN₀ ν hν
  let Mnew := fairPhaseMeanCellMatrix D F (Nat.mul_pos hN (Nat.mul_pos hM hk)) ν hν
  let a := 1600 * Real.sqrt (8 * C₀)
  let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
    (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
  let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse
    (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
      (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a) ν hν t‖ ^ 2 ∂law D)
  let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ)
  let K := 16 + a ^ 2 * C₀ / 2
  let ρ := K / (K + 1 / 2 - d)
  let E := (a ^ 2 / 2 * (εerr ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d)
  have hK : 0 < K := by dsimp only [K, a]; positivity
  have hden : 0 < K + 1 / 2 - d := by
    dsimp only [K, d] at hd ⊢
    nlinarith
  have hρ : 0 ≤ ρ := div_nonneg hK.le hden.le
  have hR₀ : 0 ≤ a ^ 2 / 2 * (εerr ^ 2 * ‖p‖ ^ 2) + R := by
    dsimp only [a, R, Mn]
    positivity
  have hE : 0 ≤ E := div_nonneg hR₀ hden.le
  have hrec := actualCumulative_nestedDualEnergy_contraction
    D hfinite Ncut N M k hN hM hk hL hsmall ν hν hs hC₀ ht hts p
      good hgood hAfine hglobalScale hlocalScale hA herror hd
  dsimp only at hrec
  change (∫ a, dualCellEnergy (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
    (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a) ν hν
      (datumDiagonalScale t (pair p p)) ∂law D) ≤
    ρ * (∫ a, dualCellEnergy (smallSquare (M * k) (Nat.mul_pos hM hk))
      (anchoredAugmentedCellFaceData F (smallSquare (M * k) (Nat.mul_pos hM hk)) a) ν hν
        (datumDiagonalScale t (pair p p)) ∂law D) + E at hrec
  have hmain := cumulativeNormalized_changingCell_defect_and_scale_of_energy_comparison
    D hfinite hreflect htrans hrev Ncut₀ Ncut hN₀ (Nat.mul_pos hN (Nat.mul_pos hM hk))
      (Nat.mul_pos hM hk) ν hν t hts p hp hρ hθ hε hε1 hη hE
      (by simpa only [ρ, K, d, a] using hρθ) hrec hinitial
      (by simpa only [actualCumulativeNestedCell, largeSquare, partitionSquare, squareRect] using hOuter)
  exact hmain

end
end SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix.Client
