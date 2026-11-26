/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalCorrectedTerminalRealMoment
import SquareIce.Probability.CorrectedNaturalPrefixLoss
import SquareIce.Probability.QuenchedJ1TerminalL2CovarianceClient

/-!
# Concrete clients for real corrected terminal moments

The nonconstant local east-arrow corrector is real-valued, so the exact
real/imaginary bridge applies to it.  Independently, the existing
zero-corrector diagonal-drift client evaluates the terminal residual second
moments exactly on both axes.  This calculation is deliberately not presented
as residual negligibility at paper scaling.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology ProbabilityTheory ComplexConjugate

set_option autoImplicit false

namespace SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMomentClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalNormalizedDiagonalBracket
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

/-- The nonconstant local-arrow corrector satisfies the reality premise. -/
theorem realValuedObservable_diagonalArrowObservable :
    RealValuedObservable diagonalArrowObservable := by
  intro ω
  simp [diagonalArrowObservable, InfiniteVolume.arrow]

/-- The same nonconstant corrector has exactly zero imaginary second moment on
every quenched fibre, at every time and every start. -/
theorem diagonalArrow_terminalImagSecondMoment_eq_zero
    (i : Axis) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    correctedTerminalImagSecondMoment i diagonalArrowObservable ω start s = 0 := by
  unfold correctedTerminalImagSecondMoment
  simp [im_continuousCorrectedProcess_of_realValued
    realValuedObservable_diagonalArrowObservable]

/-- At scale two and time two, the real corrected terminal moment is exactly
one quarter of the physical complex occupation/current/residue moment. -/
theorem diagonalArrow_dyadic_normalizedRealSecondMoment
    (ω : Environment) :
    normalizedCorrectedRealSecondMoment 2 0 diagonalArrowObservable ω 0 2 =
      ((2 : ℝ) ^ 2)⁻¹ * correctedTerminalSecondMoment 0
        diagonalArrowObservable ω 0 2 := by
  exact normalizedCorrectedRealSecondMoment_eq_complex_of_realValued
    realValuedObservable_diagonalArrowObservable 2 0 ω 0 2

/-- On the deterministic diagonal environment with zero corrector, the first
normalized residual has exact second moment `(T/a_T)²` under every probability
law on clock and outgoing choices.  No clock-goodness or stationarity premise
is needed. -/
theorem diagonal_zeroCorrector_firstResidual_second_moment
    (μ : Measure QuenchedSpace) [IsProbabilityMeasure μ]
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) :
    (∫ z : QuenchedSpace,
      (annealedTerminalL2Residual exitVisibilityZeroObservable sbar T 0
        (z.1, (exitVisibilityDiagonalEnvironment, z.2))) ^ 2 ∂μ) =
      ((paperSpatialScale sbar T)⁻¹ * (T : ℝ)) ^ 2 := by
  simp_rw [diagonal_zeroCorrector_terminalL2Residual sbar hT 0]
  simp [exitVisibilityDiagonalDrift]

/-- The second residual has the same positive second moment; its opposite
sign does not cancel in `L²`. -/
theorem diagonal_zeroCorrector_secondResidual_second_moment
    (μ : Measure QuenchedSpace) [IsProbabilityMeasure μ]
    (sbar : ℝ → ℝ) {T : ℝ≥0} (hT : T ≠ 0) :
    (∫ z : QuenchedSpace,
      (annealedTerminalL2Residual exitVisibilityZeroObservable sbar T 1
        (z.1, (exitVisibilityDiagonalEnvironment, z.2))) ^ 2 ∂μ) =
      ((paperSpatialScale sbar T)⁻¹ * (T : ℝ)) ^ 2 := by
  simp_rw [diagonal_zeroCorrector_terminalL2Residual_one_axis sbar hT]
  simp

end

end SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMomentClient
