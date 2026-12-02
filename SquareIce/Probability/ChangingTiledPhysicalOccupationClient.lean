/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.ChangingCorrectedPhysicalOccupation
import SquareIce.Probability.QuenchedJ1ChangingTiledTerminalClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Native changing-tiled physical occupation client

This client instantiates the changing-observable occupation-to-moment theorem
on the actual tiled trial with time-varying field, rectangle, mass and datum.
It supplies one diagonal input of the changing-terminal covariance reduction
from quenched physical occupation.  All other statistical inputs remain open.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment
open SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
open SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk.QuenchedJ1.ChangingTiledTerminal

/-- Native changing-tiled specialization.  The field, rectangle, mass and
datum all vary with terminal time; reality comes from the actual tiled
potential.  This discharges one diagonal input of the changing-terminal
covariance reduction from quenched physical occupation, while leaving `hM`,
the diagonal-sum input and the corrector/drift residual estimate explicit. -/
theorem tendsto_integral_annealedChangingTiledTerminalCoordinate_sq_of_occupation
    (D : StationaryModel) (sbar : ℝ → ℝ)
    (G : ℝ≥0 → FiniteRangeFaceField) (U : ℝ≥0 → CellGrid.Rect)
    (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T) (P : ℝ≥0 → FiniteCell.Datum2)
    (L : ℝ)
    (hscale : Tendsto (fun T : ℝ≥0 => ((paperSpatialScale sbar T) ^ 2)⁻¹)
      atTop (𝓝 0))
    (i : Axis) (E C : ℝ)
    (hcap : ∀ (ω : Environment) (T : ℝ≥0),
      completedJumpEnergyCap i
        (changingTiledTrialObservable D G U ν hν P T) ω 0 ≤ E)
    (hres : ∀ T, unfinishedJumpL2Bound
      (changingTiledTrialObservable D G U ν hν P T) ≤ C)
    (hM : ∀ T : ℝ≥0, MemLp (fun z =>
      annealedChangingCorrectedTerminalCoordinate
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) 2
      (independentAnnealedLaw D 0))
    (b : Environment → ℝ) (hbint : Integrable b D.π)
    (hb : ∀ᶠ T : ℝ≥0 in atTop, ∀ᵐ ω ∂D.π,
      ‖normalizedCorrectedRealSecondMoment (paperSpatialScale sbar T) i
        (changingTiledTrialObservable D G U ν hν P T) ω 0 T‖ ≤ b ω)
    (hocc : ∀ᵐ ω ∂D.π, Tendsto
      (fun T : ℝ≥0 => normalizedFixedTimePhysicalOccupation
        (paperSpatialScale sbar T) i
        (changingTiledTrialObservable D G U ν hν P T) ω 0 T) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ≥0 => ∫ z,
      (annealedChangingCorrectedTerminalCoordinate
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) ^ 2
      ∂independentAnnealedLaw D 0) atTop (𝓝 L) := by
  exact tendsto_integral_annealedChangingCorrectedTerminalCoordinate_sq_of_occupation
    D sbar (changingTiledTrialObservable D G U ν hν P)
    (realValuedObservable_changingTiledTrialObservable D G U ν hν P)
    L hscale i E C hcap hres hM b hbint hb hocc

end

end SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation
