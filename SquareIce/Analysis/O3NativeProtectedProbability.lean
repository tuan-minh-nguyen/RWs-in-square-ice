/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellRecursion
import SquareIce.Components.CumulativeChangingCellCircuitTransport

/-!
# Native probability of the protected changing-cutoff event

The fixed-phase strict-circuit estimate and the corrected coherent interval
second moment are combined on the actual environment/checkerboard-phase law.
The resulting estimate concerns the literal outer-cell constant-and-cap event
used by `actualCumulative_nestedDualEnergy_contraction_protected`.
-/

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
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

/-- On one phase, the native constant-and-cap event fails either by losing the
strict circuit or by exceeding the interval cap. -/
theorem measureReal_cumulativeCellConstantCapBetween_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω ∧
      |cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω| ≤ κ}ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) / κ ^ 2 := by
  have hgeom := measureReal_cumulativeCellConstantBetween_compl_le
    D E hK hfinite M N σ U θ x hr hrR hmr hnr hmR hnR hscale
  have hmom := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound_coherent
    D E hcross S hfinite hMN σ (cellAnchor U θ x) Cs hCs hsource
  exact measureReal_compl_inter_abs_le D.π _ _ hgeom hmom.1 hmom.2.2 hκ

/-- The literal outer-cell protected event on the fair native law has an
explicit circuit-plus-Chebyshev failure bound. -/
theorem measureReal_cumulativeOuterConstantCapEvent_compl_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect) (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    (law D).real (cumulativeOuterConstantCapEvent
      D hfinite Ncut₀ Ncut₁ U κ)ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / κ ^ 2 := by
  apply measureReal_cumulativeOuterConstantCapEvent_compl_le_of_phase D hfinite Ncut₀ Ncut₁ U κ
  intro σ
  exact measureReal_cumulativeCellConstantCapBetween_compl_le
    D E hK hcross S hfinite hcut σ U 0 0 Cs hCs hsource
    hr hrR hmr hnr hmR hnR hscale hκ

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability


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
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section

/-- The uniform physical source-moment theorem supplies the constant used by
Chebyshev; no source-smallness or protected-positivity premise is exposed. -/
theorem exists_cumulativeOuterConstantCapEvent_compl_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.CoherentConsumer.CoherentE3Input D)
    {Ncut₀ Ncut₁ : ℕ} (hcut : Ncut₀ ≤ Ncut₁)
    (U : Rect)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ Cs : ℝ, 0 < Cs ∧
      (law D).real (cumulativeOuterConstantCapEvent D
        (actualOddFiniteField D E hradius) Ncut₀ Ncut₁ U κ)ᶜ ≤
      2 * (r / R) ^ E.beta +
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut₁))) / κ ^ 2 := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound
    D E hcross 1
  refine ⟨Cs, hCs, ?_⟩
  apply measureReal_cumulativeOuterConstantCapEvent_compl_le
    D E hK hcross S (actualOddFiniteField D E hradius) hcut U Cs hCs.le
  · simpa only [pow_one] using hsource
  · exact hr
  · exact hrR
  · exact hmr
  · exact hnr
  · exact hmR
  · exact hnR
  · exact hscale
  · exact hκ

/-- Square-root form used directly by the protected contraction remainder. -/
lemma protectedExceptionalTerm_le_of_compl_bound {D : StationaryModel}
    {good : Set Ω} {q Mn : ℝ}
    (hprob : (law D).real goodᶜ ≤ q) (hMn : 0 ≤ Mn)
    (p : EuclideanSpace ℝ (Fin 2)) :
    32 * Mn * ‖p‖ ^ 2 * Real.sqrt ((law D).real goodᶜ) ≤
      32 * Mn * ‖p‖ ^ 2 * Real.sqrt q := by
  have hfactor : 0 ≤ 32 * Mn * ‖p‖ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprob) hfactor

end
end SquareIce.ComponentBandBridge.O3NativeProtectedProbability
