import SquareIce.Probability.QuenchedJ1TerminalL2Covariance
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

/-!
# Nonconstant diagonal-drift client of terminal `L²` covariance control

The diagonal-arrow environment has constant nonzero drift.  With zero
corrector, the physical terminal residual is evaluated exactly.  In
particular the residual terms in the covariance expansion have not been
silently set to zero.  This deterministic client does not supply the random
corrected-bracket or residual-vanishing premises of the main theorem.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

noncomputable section

/-- At a diagonal-arrow environment and zero corrector, the actual residual
is the normalized occupied drift.  The raw choices and realized clock remain
arbitrary, including the fallback clock. -/
theorem diagonal_zeroCorrector_terminalL2Residual
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) (i : Axis)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    annealedTerminalL2Residual exitVisibilityZeroObservable sbar T i
      (z.1, (exitVisibilityDiagonalEnvironment, z.2)) =
    (paperSpatialScale sbar T)⁻¹ * (T : ℝ) * (exitVisibilityDiagonalDrift i).re := by
  rw [annealedTerminalL2Residual_eq_correctorDrift _ _ hT]
  unfold annealedCorrectorDriftResidual
  have h := diagonal_zeroCorrector_reconstruction (0 : Lattice)
  have hdrift (C : ℕ → Choice) (n : ℕ) :
      continuousCorrectedDrift i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment 0 C n = exitVisibilityDiagonalDrift i :=
    h.2 C n i
  have hint : (fun s : ℝ => continuousCorrectedDrift i exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment 0 z.2 ((realizedJumpClock z.1).count s)) =
      fun _ => exitVisibilityDiagonalDrift i := by
    funext s
    exact hdrift z.2 ((realizedJumpClock z.1).count s)
  rw [hint]
  simp [exitVisibilityZeroObservable, intervalIntegral.integral_const,
    exitVisibilityDiagonalDrift]
  ring

/-- The first diagonal-drift residual component is strictly nonzero at every
positive time and positive spatial scale. -/
theorem diagonal_zeroCorrector_terminalL2Residual_zero_axis_ne
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0)
    (ha : 0 < paperSpatialScale sbar T) (z : RateTwoClockSpace × (ℕ → Choice)) :
    annealedTerminalL2Residual exitVisibilityZeroObservable sbar T 0
      (z.1, (exitVisibilityDiagonalEnvironment, z.2)) ≠ 0 := by
  rw [diagonal_zeroCorrector_terminalL2Residual sbar hT 0 z]
  have hTi : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hT)
  have hv : (exitVisibilityDiagonalDrift 0).re = 1 := rfl
  rw [hv]
  positivity

/-- Second-axis evaluation exposes the opposite, equally nonzero drift sign. -/
theorem diagonal_zeroCorrector_terminalL2Residual_one_axis
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    annealedTerminalL2Residual exitVisibilityZeroObservable sbar T 1
      (z.1, (exitVisibilityDiagonalEnvironment, z.2)) =
    -((paperSpatialScale sbar T)⁻¹ * (T : ℝ)) := by
  rw [diagonal_zeroCorrector_terminalL2Residual sbar hT 1 z]
  change (paperSpatialScale sbar T)⁻¹ * (T : ℝ) * (-1 : ℝ) = _
  ring

end
end SquareIce.FullPlaneWalk.QuenchedJ1
