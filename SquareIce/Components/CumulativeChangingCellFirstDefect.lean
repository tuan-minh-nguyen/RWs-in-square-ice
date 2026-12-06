/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellCircuitTransport
import SquareIce.Components.O1FirstDefect

set_option warningAsError true
set_option autoImplicit false

/-!
# First-defect transport to the actual changing-cell event

The geometric part of `CumulativeChangingCellCircuitTransport` needs only the
first failure of a two-orientation nested circuit. This module keeps its
actual finite rectangular cell, both cutoffs, real radii, translated event,
and probability normalizations, while replacing the final strict-arm-count
probability estimate by the stated first-defect estimate.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set
open scoped Classical

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The literal changing-cell failure probability from a first-defect bound.
No identification of an auxiliary arm count with `actualStrictJordanCutArmK`
is used. The argument order of `hfirst` is inner radius then outer radius;
its call site below converts to the field order of `Inputs.firstDefect`. -/
theorem measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {β R r : ℝ} (_hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β))
    (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}ᶜ ≤
      2 * (r / R) ^ β := by
  let a := cellAnchor U θ x - phaseAnchor σ
  let z := phaseAnchor σ
  let G : Set Environment := actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊
  let A : Set Environment := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  have hsub : Aᶜ ⊆ (SquareIce.translate z ⁻¹' G)ᶜ := by
    intro ω hω hgood
    apply hω
    exact cumulativeCellConstantBetween_of_mem_translated_circuit
      D hfinite M N σ U θ x hmr hnr hmR hnR hscale hgood
  have hmono : D.π.real Aᶜ ≤ D.π.real (SquareIce.translate z ⁻¹' G)ᶜ :=
    measureReal_mono hsub
  have hcompl : (SquareIce.translate z ⁻¹' G)ᶜ =
      SquareIce.translate z ⁻¹' Gᶜ := by
    ext ω
    simp
  have hmeasure : D.π (SquareIce.translate z ⁻¹' G)ᶜ = D.π Gᶜ := by
    rw [hcompl]
    exact (D.stationary z).measure_preimage
      (measurableSet_actualTwoOrientationNestedCircuitEvent a _ _).compl.nullMeasurableSet
  have hfail := hfirst a r R hr hrR
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : 0 ≤ 2 * (r / R) ^ β :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hr0 hR0.le) _)
  have hfailReal : D.π.real Gᶜ ≤ 2 * (r / R) ^ β := by
    have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      ENNReal.ofReal_ne_top).2 hfail
    change (D.π Gᶜ).toReal ≤ _ at hreal
    rw [ENNReal.toReal_ofReal hq] at hreal
    exact hreal
  change D.π.real Aᶜ ≤ _
  calc
    _ ≤ D.π.real (SquareIce.translate z ⁻¹' G)ᶜ := hmono
    _ = D.π.real Gᶜ := congrArg ENNReal.toReal hmeasure
    _ ≤ _ := hfailReal

/-- The same transport directly from the current first-defect statistical
interface. Its positive exponent is retained; no higher-arm tail is added. -/
theorem measureReal_cumulativeCellConstantBetween_compl_le_of_inputs
    (D : StationaryModel) (A : O1FirstDefect.Inputs D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    D.π.real {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}ᶜ ≤
      2 * (r / R) ^ A.beta := by
  exact measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
    D hfinite M N σ U θ x A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)
      hr hrR hmr hnr hmR hnR hscale

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect
