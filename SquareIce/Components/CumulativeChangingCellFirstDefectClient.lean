/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFirstDefectCelstart
import SquareIce.Analysis.O3NativeProtectedPositivity

set_option warningAsError true
set_option autoImplicit false

/-! A nonempty two-cutoff client and the axiom audit for the first-defect port. -/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set
open scoped Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Client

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
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair
open SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.Scale

noncomputable section

/-- The actual fair phase/independent-offset response from cutoff `7` to `8`
on a two-by-two cell, with real inner/outer radii `4` and `16`. The two error
factors are proved positive as well, so this does not test an empty band or a
zero rough factor. -/
theorem twoByTwo_adjacent_fairResponse_client
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) (x : Lattice)
    (s : ℝ) (hνs : 1 ≤ s) (P : Datum2)
    (hcutM : (7 + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (8 + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (Cs : ℝ) (hCs : 0 < Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a : Ω × GridOffset (squareRect 2 (by norm_num)),
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          8 a.1.2 (squareRect 2 (by norm_num)) a.2 x 1 (by linarith) P a.1.1 -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          7 a.1.2 (squareRect 2 (by norm_num)) a.2 x 1 (by linarith) P a.1.1
        ∂(law D).prod (offsetLaw (squareRect 2 (by norm_num)))) ≤
        4 * (1 : ℝ)⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ 7) ((2 : ℝ) ^ 8))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          ((4 : ℝ) / 16) ^ (E.beta / 2) ∧
      0 < (ComponentSigns.oddDF 1 : ℝ) * Cs *
        (BandMoments.bandJ ((2 : ℝ) ^ 7) ((2 : ℝ) ^ 8) : ℝ) ∧
      0 < Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
        ((4 : ℝ) / 16) ^ (E.beta / 2) := by
  obtain ⟨C₀, hC₀, h⟩ :=
    exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect
      D E hradius hfirst hcross S L hL (M := 7) (N := 8) (by norm_num)
      (squareRect 2 (by norm_num)) x 1 s (by norm_num) hνs P hcutM hcutN hp hq
      Cs hCs.le hsource (R := (16 : ℝ)) (r := (4 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num [squareRect]) (by norm_num [squareRect])
      (by norm_num [dyadicScale])
  have hs : 0 < s := by linarith
  refine ⟨C₀, hC₀, ?_,
    O3NativeProtectedProbability.protectedPositiveCap_chebyshevNumerator_pos hCs 7 8,
    by positivity⟩
  simpa using h

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Client

#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.measureReal_cumulativeCellConstantBetween_compl_le_of_inputs
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.fairNeZeroM
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.fairNeZeroN
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.fairOffsetProbability
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.fairJointProbability
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.memLp_fairCumulativeNativeCoarseResponse
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.measurableSet_fairCellConstantBetween_initial
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.integral_fair_initial_eq_offset_phase
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.integral_fairNativeCoarseResponse_eq_phase_jointResponse
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.integral_dualCellEnergy_add_two_eq_fairNativeResponse
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.Scale.exists_fairCelstart_dualCellEnergy_logWidth_manuscriptScale_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair.Scale.exists_fairCelstart_dualCellEnergy_logarithmicBand_manuscriptScale_of_firstDefect
#print axioms SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Client.twoByTwo_adjacent_fairResponse_client
