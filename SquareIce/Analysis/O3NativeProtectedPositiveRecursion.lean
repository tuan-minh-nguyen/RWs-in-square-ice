/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3NativeProtectedPositivity

/-! # Protected recursion with a strictly positive protected event -/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set

namespace SquareIce.ComponentBandBridge.O3NativeProtectedProbability

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Protected recursion at the normalized Chebyshev cap.  The protected
mass is at least `1/4`, and the unchanged contraction is returned with the
same source-moment constant and cap. -/
theorem actualCumulative_nestedDualEnergy_contraction_protected_positiveCap
    (D : StationaryModel)
    (Tails : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, Tails.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hradius : ActualRadiusCircuitInterface D Tails)
    (hcross : ActualSameScaleCrossingInterface D Tails)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
    (hL : 2 ≤ N * (M * k))
    (hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4)
    (ν : ℝ) (hν : 0 < ν) {s C₀ ε : ℝ}
    (hs : ν ≤ s) (hC₀ : 0 ≤ C₀)
    (Cs : ℝ) (hCs : 0 < Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    {Rann r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ Rann / 2)
    (hcellr : N * (M * k) ≤ ⌊r⌋₊) (hcellR : N * (M * k) ≤ ⌊Rann⌋₊)
    (hcircuit : 1 + 4 * (⌊Rann⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    (hgeom : 2 * (r / Rann) ^ Tails.beta ≤ 1 / 2)
    (hAfineOld : ∀ a ∈ cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D Tails hradius) Ncut₀ Ncut₁
        (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (protectedPositiveCap Cs Ncut₀ Ncut₁),
      ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeNestedCell D (actualOddFiniteField D Tails hradius)
                Ncut₀ N M k hN hM hk a))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hglobalScale : ((M * k : ℕ) : ℝ) ≤
      Real.sqrt (2 * propagatedCoarseConstant C₀ ν s 0 (protectedPositiveCap Cs Ncut₀ Ncut₁) * ν / s) *
        ((N * (M * k) : ℕ) : ℝ))
    (hlocalScale : (k : ℝ) ≤
      Real.sqrt (2 * propagatedCoarseConstant C₀ ν s 0 (protectedPositiveCap Cs Ncut₀ Ncut₁) * ν / s) *
        ((M * k : ℕ) : ℝ))
    (hAOld : ∀ a ∈ cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D Tails hradius) Ncut₀ Ncut₁
        (largeSquare N (M * k) hN (Nat.mul_pos hM hk)) (protectedPositiveCap Cs Ncut₀ Ncut₁),
      ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D (actualOddFiniteField D Tails hradius)
              Ncut₀ N M k hN hM hk a)))
        (datumConstant (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (potZero (smallSquare (M * k) (Nat.mul_pos hM hk)))
        (solZero (smallSquare (M * k) (Nat.mul_pos hM hk))) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (herror : (∫ a, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeNestedCell D (actualOddFiniteField D Tails hradius)
              Ncut₁ N M k hN hM hk a))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2)
    (hd : 4 * (200 * Real.sqrt (8 * propagatedCoarseConstant C₀ ν s 0 (protectedPositiveCap Cs Ncut₀ Ncut₁)) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2) :
    1 / 4 ≤ (law D).real (cumulativeOuterConstantCapEvent D
      (actualOddFiniteField D Tails hradius) Ncut₀ Ncut₁
      (largeSquare N (M * k) hN (Nat.mul_pos hM hk))
      (protectedPositiveCap Cs Ncut₀ Ncut₁)) ∧
      let F := cumulativeAugmentedFaceField D (actualOddFiniteField D Tails hradius) Ncut₁
      let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
      let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
      let g := actualCumulativeNestedCell D (actualOddFiniteField D Tails hradius)
        Ncut₁ N M k hN hM hk
      let P := datumDiagonalScale t (pair p p)
      let E := fun a => dualCellEnergy U (g a) ν hν P
      let gm := ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData F Q a) ν hν P ∂law D
      let C₁ := propagatedCoarseConstant C₀ ν s 0 (protectedPositiveCap Cs Ncut₀ Ncut₁)
      let a := 1600 * Real.sqrt (8 * C₁)
      let d := 4 * (200 * Real.sqrt (8 * C₁) + 64) *
        (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
      let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U (g a) ν hν t‖ ^ 2 ∂law D)
      let R := 16 * (200 * Real.sqrt (8 * C₁) + 64) *
          (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
          Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
        32 * Mn * ‖p‖ ^ 2 * Real.sqrt (2 * (r / Rann) ^ Tails.beta +
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / (protectedPositiveCap Cs Ncut₀ Ncut₁) ^ 2)
      let K := 16 + a ^ 2 * C₁ / 2
      (∫ a, E a ∂law D) ≤ (K / (K + 1 / 2 - d)) * gm +
        (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R) / (K + 1 / 2 - d) := by
  dsimp only
  let hfinite := actualOddFiniteField D Tails hradius
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let good := cumulativeOuterConstantCapEvent D hfinite Ncut₀ Ncut₁ U (protectedPositiveCap Cs Ncut₀ Ncut₁)
  have hmr : U.m ≤ ⌊r⌋₊ := by
    change N * (M * k) ≤ ⌊r⌋₊
    exact hcellr
  have hmR : U.m ≤ ⌊Rann⌋₊ := by
    change N * (M * k) ≤ ⌊Rann⌋₊
    exact hcellR
  have hprob : (law D).real goodᶜ ≤
      2 * (r / Rann) ^ Tails.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / (protectedPositiveCap Cs Ncut₀ Ncut₁) ^ 2 := by
    exact measureReal_cumulativeOuterConstantCapEvent_compl_le
      D Tails hK hcross S hfinite hcut U Cs hCs.le
      hsource hr hrR hmr hmr hmR hmR hcircuit
      (protectedPositiveCap_pos hCs Ncut₀ Ncut₁)
  have hpositive := one_quarter_le_measureReal_cumulativeOuterConstantCapEvent_positiveCap
    D Tails hK hcross S hfinite hcut U Cs hCs hsource hr hrR hmr hmr hmR hmR
    hcircuit hgeom
  refine ⟨hpositive, ?_⟩
  let C₁ := propagatedCoarseConstant C₀ ν s 0 (protectedPositiveCap Cs Ncut₀ Ncut₁)
  let a := 1600 * Real.sqrt (8 * C₁)
  let d := 4 * (200 * Real.sqrt (8 * C₁) + 64) *
    (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ))
  let F := cumulativeAugmentedFaceField D hfinite Ncut₁
  let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
  let g := actualCumulativeNestedCell D hfinite Ncut₁ N M k hN hM hk
  let P := datumDiagonalScale t (pair p p)
  let E := fun a => dualCellEnergy U (g a) ν hν P
  let gm := ∫ a, dualCellEnergy Q (anchoredAugmentedCellFaceData F Q a) ν hν P ∂law D
  let Mn := Real.sqrt (∫ a, ‖normalizedCellCoarse U (g a) ν hν t‖ ^ 2 ∂law D)
  let R₀ := 16 * (200 * Real.sqrt (8 * C₁) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ)
  let R₁ := 16 * (200 * Real.sqrt (8 * C₁) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) * ν⁻¹ *
      Real.sqrt (∫ _a, F.bound ^ 2 ∂law D) * Mn * ‖p‖ ^ 2 +
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt (2 * (r / Rann) ^ Tails.beta +
      ((ComponentSigns.oddDF 1 : ℝ) * Cs *
        (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / (protectedPositiveCap Cs Ncut₀ Ncut₁) ^ 2)
  let K := 16 + a ^ 2 * C₁ / 2
  have hexception : 32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ) ≤
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt (2 * (r / Rann) ^ Tails.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / (protectedPositiveCap Cs Ncut₀ Ncut₁) ^ 2) :=
    protectedExceptionalTerm_le_of_compl_bound hprob (Real.sqrt_nonneg _) p
  have hR : R₀ ≤ R₁ := by
    dsimp only [R₀, R₁]
    nlinarith only [hexception]
  have hmain := actualCumulative_nestedDualEnergy_contraction_protected
    D hfinite hcut N M k hN hM hk hL hsmall ν hν hs hC₀ ht hts p
    hAfineOld hglobalScale hlocalScale hAOld herror hd
  change (∫ a, E a ∂law D) ≤ (K / (K + 1 / 2 - d)) * gm +
    (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₀) / (K + 1 / 2 - d) at hmain
  change (∫ a, E a ∂law D) ≤ (K / (K + 1 / 2 - d)) * gm +
    (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₁) / (K + 1 / 2 - d)
  have hC₁ : 0 ≤ C₁ := propagatedCoarseConstant_nonneg hC₀
  have hKn : 0 ≤ K := by dsimp only [K, a]; positivity
  have hden : 0 < K + 1 / 2 - d := by
    dsimp only [K, d] at hKn hd ⊢
    nlinarith
  have hquot : (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₀) / (K + 1 / 2 - d) ≤
      (a ^ 2 / 2 * (ε ^ 2 * ‖p‖ ^ 2) + R₁) / (K + 1 / 2 - d) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl hR) hden.le
  exact hmain.trans (add_le_add le_rfl hquot)


end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability
