/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellFairInitial

/-!
# Changing-cell recursion with native fair initial energy

This client discharges the `hinitial` argument of the accepted nested changing-
cell output by the fair-datum `celstart` estimate.  It specializes the old fair
cell to the contraction's small cell, of side `M*k`.  The outer normalized
error, normalized tile error, good-event coarse bounds, contraction ratio and
all geometric scale conditions remain explicit.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ChangingCellFairInitial.Client

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3ActualInitialEnergy
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix.Client
open SquareIce.ComponentBandBridge.O3ChangingCellFairInitial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Native fair-`celstart` initial statistics fed into the actual nested
changing-cell recursion.  The existential constant is the uniform strict-
circuit constant supplied by the initial-estimate theorem. -/
theorem actualCumulative_nestedDualEnergy_changingCell_output_fairCelstart
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Lband : ℝ) (hLband : 0 ≤ Lband)
    (Ncut₀ Ncut N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hMN : Ncut₀ ≤ Ncut)
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 1 ≤ ν) {C₀ εerr : ℝ}
    (hs : ν ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (Nat.mul_pos hM hk) ν (by linarith)))
    (hC₀ : 0 ≤ C₀) (t : ℝ) (ht : t ≠ 0)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (Nat.mul_pos hM hk) ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (Ncut₀ + 1 : ℝ) ≤ Lband * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (Nat.mul_pos hM hk) ν (by linarith))) ^ 2)
    (hcutN : (Ncut + 1 : ℝ) ≤ Lband * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        (Nat.mul_pos hM hk) ν (by linarith))) ^ 2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {Rradius rradius : ℝ} (hr : 4 ≤ rradius) (hrR : rradius ≤ Rradius / 2)
    (hcellr : M * k ≤ ⌊rradius⌋₊) (hcellR : M * k ≤ ⌊Rradius⌋₊)
    (hcircuit : 1 + 4 * (⌊Rradius⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν (by linarith)
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
                Ncut N M k hN hM hk a))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * ((meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
          (Nat.mul_pos hM hk) ν (by linarith)) * ‖WithLp.fst X‖ ^ 2 +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
            (Nat.mul_pos hM hk) ν (by linarith)))⁻¹ * ‖WithLp.snd X‖ ^ 2)))
    (hglobalScale : ((M * k : ℕ) : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / (meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
          (Nat.mul_pos hM hk) ν (by linarith)))) *
        ((N * (M * k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * C₀ * ν / (meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
          (Nat.mul_pos hM hk) ν (by linarith)))) *
        ((M * k : ℕ) : ℝ))
    (hA : ∀ a ∈ good, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν (by linarith)
        (streamOperator (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
              Ncut N M k hN hM hk a)))
        (datumConstant (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M * k) (Nat.mul_pos hM hk))) X) ≤
      C₀ * ((meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
          (Nat.mul_pos hM hk) ν (by linarith)) * ‖WithLp.fst X‖ ^ 2 +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
            (Nat.mul_pos hM hk) ν (by linarith)))⁻¹ * ‖WithLp.snd X‖ ^ 2)))
    (herror : (∫ a, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
              Ncut N M k hN hM hk a)) ν (by linarith) t -
          ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ εerr ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2)
    {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hρθ : (16 + (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2) /
        (16 + (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2 + 1 / 2 -
          4 * (200 * Real.sqrt (8 * C₀) + 64) *
            (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))) ≤ θ / (1 + ε))
    (hOuter : (∫ a, ‖normalizedCellCoarse (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
      (actualCumulativeNestedCell D (actualOddFiniteField D E hradius)
        Ncut N M k hN hM hk a) ν (by linarith) t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) :
    let hfinite := actualOddFiniteField D E hradius
    let F := cumulativeAugmentedFaceField D hfinite Ncut
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) (Nat.mul_pos hM hk) ν (by linarith)
    let Mnew := fairPhaseMeanCellMatrix D F
      (Nat.mul_pos hN (Nat.mul_pos hM hk)) ν (by linarith)
    let a := 1600 * Real.sqrt (8 * C₀)
    let d := 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
    let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
        (actualCumulativeNestedCell D hfinite Ncut N M k hN hM hk a)
          ν (by linarith) t‖ ^ 2 ∂law D)
    let R := 16 * (200 * Real.sqrt (8 * C₀) + 64) *
        (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
        Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ)
    let K := 16 + a ^ 2 * C₀ / 2
    let ρ := K / (K + 1 / 2 - d)
    let Eout := (a ^ 2 / 2 * (εerr ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d)
    let η : ℝ → ℝ := fun C =>
      4 * ν⁻¹ * (meanCellInverseFlux M₀)⁻¹ *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
      Real.sqrt (4 * C) * meanCellInverseFlux M₀ * Real.sqrt 2 *
        (rradius / Rradius) ^ (E.beta / 2)
    ∃ C : ℝ, 0 < C ∧
      meanCellDefect Mnew ≤ θ * meanCellDefect M₀ +
          2 * (1 + ε) * (ρ * η C + Eout) -
        2 * (oldScaleCurrentResidual M₀ Mnew) ^ 2 ∧
      |meanCellInverseFlux Mnew - meanCellInverseFlux M₀| ≤
        meanCellInverseFlux M₀ * ε / (1 - ε) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := smallSquare (M * k) (Nat.mul_pos hM hk)
  let M₀ := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut₀) (Nat.mul_pos hM hk) ν (by linarith)
  let s := meanCellInverseFlux M₀
  let η : ℝ → ℝ := fun C =>
    4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
      (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
    Real.sqrt (4 * C) * s * Real.sqrt 2 * (rradius / Rradius) ^ (E.beta / 2)
  obtain ⟨C, hC, hinitial⟩ := exists_fairCelstart_dualCellEnergy_band
    D E hradius hK hcross S hreflect htrans hrev Lband hLband hMN
    (Nat.mul_pos hM hk) ν hν t hts p hp hcutM hcutN Cs hCs hsource hr hrR
    hcellr hcellr hcellR hcellR hcircuit
  have hν0 : 0 < ν := by linarith
  have hs0 : 0 < s := hν0.trans_le hs
  have hr0 : 0 ≤ rradius := by linarith
  have hR0 : 0 < Rradius := by linarith
  have hpow : 0 ≤ (rradius / Rradius) ^ (E.beta / 2) :=
    Real.rpow_nonneg (div_nonneg hr0 hR0.le) _
  have hη : 0 ≤ η C := by
    dsimp only [η]
    positivity
  have hinitial' : (∫ a, dualCellEnergy U
      (anchoredAugmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut) U a)
        ν hν0 (datumDiagonalScale t (pair p p)) ∂law D) ≤
      meanCellDefect M₀ / 2 + η C := by
    simpa only [η, M₀, s, U, smallSquare, partitionSquare, squareRect] using hinitial
  have hmain := actualCumulative_nestedDualEnergy_changingCell_output
    D hfinite hreflect htrans hrev Ncut₀ Ncut (M * k) N M k
      (Nat.mul_pos hM hk) hN hM hk hL hsmall ν hν0 hs hC₀ t ht hts p hp
      good hgood hAfine hglobalScale hlocalScale hA herror hd hθ hε hε1 hη hρθ
      hinitial' hOuter
  refine ⟨C, hC, ?_⟩
  simpa only [η, M₀, s] using hmain

end

end SquareIce.ComponentBandBridge.O3ChangingCellFairInitial.Client
