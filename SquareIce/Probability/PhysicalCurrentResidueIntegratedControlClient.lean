/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PhysicalCurrentResidueIntegratedControl

/-!
# Concrete client for integrated current/residue control

The zero bounded observable gives a zero corrector but leaves the raw unit-step
walk in place. Its unfinished second-moment envelope is the positive constant
`5`, so the specialized bound does not delete the unfinished self/cross term.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControlClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControl
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope

/-- Zero corrector/observable used only for the concrete model client. -/
def residueControlZeroObservable : BoundedObservable where
  toFun := fun _ => 0
  measurable := measurable_const
  bound := 0
  norm_le _ := by simp

/-- The zero-observable unfinished envelope is positive: the rate-two drift
and raw completed-jump terms have not been set to zero. -/
theorem unfinishedJumpL2Bound_residueControlZeroObservable :
    unfinishedJumpL2Bound residueControlZeroObservable = 5 := by
  norm_num [unfinishedJumpL2Bound, residueControlZeroObservable]

/-- Actual inverse-square normalized correction estimate at unit positive time,
with the zero-observable constants computed and all model-dependent energy and
terminal-envelope terms retained. -/
theorem zeroObservable_unitTime_normalizedCurrentResidueCorrection_le
    (ω : Environment) (start : Lattice) :
    (∫ z, |((2 : ℝ) ^ 2)⁻¹ * physicalCurrentResidueCorrection 0
        residueControlZeroObservable ω start 1 z| ∂independentQuenchedLaw ω start) ≤
      ((2 : ℝ) ^ 2)⁻¹ *
        (completedJumpEnergyCap 0 residueControlZeroObservable ω start + 5 +
          2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope 0
            residueControlZeroObservable ω start 1 + 2 * 5) * 5)) := by
  have h := integral_abs_inverseSquare_normalizedPhysicalCurrentResidueCorrection_le_envelope
    2 0 residueControlZeroObservable ω start (s := 1) (by norm_num)
  simpa only [unfinishedJumpL2Bound_residueControlZeroObservable] using h

end

end SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControlClient
