/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.QuenchedJ1ChangingTerminalL2Covariance
import SquareIce.Probability.CorrectedNaturalTiledRealCovariation

/-!
# Native changing tiled-corrector terminal client

The changing observable is the literal offset-marginal tiled-cell corrector,
with the finite-range field, cell rectangle, mass and datum all allowed to
vary with terminal time.  This is not a fixed-corrector application.  The
actual tiled potential is proved real-valued.  Exact changing-corrector/drift
residuals and the polarized `L²` covariance theorem are then instantiated on
that native family; all statistical second-moment inputs remain explicit.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1.ChangingTiledTerminal

open InfiniteVolume
open InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CorrectedNaturalTiledRealCovariation
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

noncomputable section

/-- The actual changing tiled-cell bounded observable used at terminal time
`T`.  Every cell parameter may vary; no constant-field subsequence or fixed
band is selected. -/
def changingTiledTrialObservable
    (D : StationaryModel) (G : ℝ≥0 → FiniteRangeFaceField)
    (U : ℝ≥0 → CellGrid.Rect) (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T)
    (P : ℝ≥0 → FiniteCell.Datum2) : ℝ≥0 → BoundedObservable :=
  fun T => tiledTrialObservable D (G T) (U T) (ν T) (hν T) (P T)

@[simp] theorem changingTiledTrialObservable_apply
    (D : StationaryModel) (G : ℝ≥0 → FiniteRangeFaceField)
    (U : ℝ≥0 → CellGrid.Rect) (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T)
    (P : ℝ≥0 → FiniteCell.Datum2) (T : ℝ≥0) :
    changingTiledTrialObservable D G U ν hν P T =
      tiledTrialObservable D (G T) (U T) (ν T) (hν T) (P T) := rfl

/-- Reality holds at every member of the changing tiled family, directly
from its integral of the actual real tiled potential. -/
theorem realValuedObservable_changingTiledTrialObservable
    (D : StationaryModel) (G : ℝ≥0 → FiniteRangeFaceField)
    (U : ℝ≥0 → CellGrid.Rect) (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T)
    (P : ℝ≥0 → FiniteCell.Datum2) (T : ℝ≥0) :
    RealValuedObservable (changingTiledTrialObservable D G U ν hν P T) := by
  exact realValuedObservable_tiledTrialObservable
    D (G T) (U T) (ν T) (hν T) (P T)

/-- The native changing tiled residual is exactly its corrector increment
plus the complete occupied drift, with no fixed-cell or fixed-datum premise. -/
theorem changingTiledTerminalL2Residual_eq_correctorDrift
    (D : StationaryModel) (sbar : ℝ → ℝ)
    (G : ℝ≥0 → FiniteRangeFaceField) (U : ℝ≥0 → CellGrid.Rect)
    (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T) (P : ℝ≥0 → FiniteCell.Datum2)
    {T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (Environment × (ℕ → Choice))) :
    annealedChangingTerminalL2Residual
        (changingTiledTrialObservable D G U ν hν P) sbar T i z =
      annealedChangingCorrectorDriftResidual
        (changingTiledTrialObservable D G U ν hν P) sbar T i z := by
  exact annealedChangingTerminalL2Residual_eq_correctorDrift
    (changingTiledTrialObservable D G U ν hν P) sbar hT i z

/-- Actual changing tiled-cell consumer of the polarized terminal `L²`
corrector-removal theorem.  The corrected axis/plus limits and normalized
corrector-drift residual limit are exactly the remaining statistical inputs;
none is silently derived from reality or from the cell construction. -/
theorem normalizedIdentityCovariance_of_changingTiledTrial_correctorDrift_polarized_L2
    (D : StationaryModel) (sbar : ℝ → ℝ)
    (G : ℝ≥0 → FiniteRangeFaceField) (U : ℝ≥0 → CellGrid.Rect)
    (ν : ℝ≥0 → ℝ) (hν : ∀ T, 0 < ν T) (P : ℝ≥0 → FiniteCell.Datum2)
    (hM : ∀ (T : ℝ≥0) (i : Axis), MemLp (fun z =>
      annealedChangingCorrectedTerminalCoordinate
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) 2
      (independentAnnealedLaw D 0))
    (hE : ∀ (T : ℝ≥0) (i : Axis), MemLp (fun z =>
      annealedChangingTerminalL2Residual
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) 2
      (independentAnnealedLaw D 0))
    (hdiag : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 1))
    (hplus : Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectedTerminalCoordinate
          (changingTiledTrialObservable D G U ν hν P) sbar T 0 z +
        annealedChangingCorrectedTerminalCoordinate
          (changingTiledTrialObservable D G U ν hν P) sbar T 1 z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 2))
    (hres : ∀ (i : Axis), Tendsto (fun T : ℝ≥0 =>
      ∫ z, (annealedChangingCorrectorDriftResidual
        (changingTiledTrialObservable D G U ν hν P) sbar T i z) ^ 2
        ∂independentAnnealedLaw D 0) atTop (𝓝 0)) :
    NormalizedIdentityCovariance D sbar 0 := by
  exact normalizedIdentityCovariance_of_changing_correctorDrift_polarized_L2
    D sbar (changingTiledTrialObservable D G U ν hν P) hM hE hdiag hplus hres

end
end SquareIce.FullPlaneWalk.QuenchedJ1.ChangingTiledTerminal
