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
