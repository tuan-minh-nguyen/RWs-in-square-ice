/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedPlanarCurrentResidueBridge
import SquareIce.Probability.PhysicalCurrentResidueIntegratedControlClient

/-!
# Dyadic and inverse-zero clients for the planar current/residue bridge

The zero bounded observable leaves the raw unit-step walk and its positive
unfinished-jump budget in place.  At `T=2`, `q=1`, `a=2` the residue
normalizer is exactly `1/4`, and its explicit envelope is strictly positive.
At `a=0` Lean's inverse-zero convention makes both integrated residue axes
exactly zero.  Neither calculation supplies an environment-integrability or
summability premise for the main common-event theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridgeClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.PhysicalCurrentResidueIntegratedControlClient
open SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridge

/-- The zero-observable family used on the two physical residue axes. -/
def zeroObservableResidueFamily : Axis → BoundedObservable :=
  fun _ => residueControlZeroObservable

/-- Raw dyadic horizon calculation: `T=2` and `q=1` give physical time two. -/
theorem physicalRawHorizon_two_one :
    physicalRawHorizon 2 1 = 2 := by
  norm_num [physicalRawHorizon]

/-- Lean's inverse-zero convention is retained literally on both axes. -/
theorem quenchedIntegratedNormalizedCurrentResidueBothAxes_zero_normalization
    (T : ℝ) (F : Axis → BoundedObservable) (ω : Environment)
    (start : Lattice) (q : ℝ≥0) :
    quenchedIntegratedNormalizedCurrentResidueBothAxes 0 T F ω start q = 0 := by
  simp [quenchedIntegratedNormalizedCurrentResidueBothAxes,
    quenchedIntegratedNormalizedCurrentResidue]

/-- One-axis nonzero dyadic comparison at `T=2`, `q=1`, `a=2`.
The zero corrector does noterase the raw-walk self/cross terms: `5` and the
actual energy/terminal envelope remain visible. -/
theorem zeroObservable_dyadic_current_residue_le
    (ω : Environment) (start : Lattice) :
    quenchedIntegratedNormalizedCurrentResidue 2 2 0
      residueControlZeroObservable ω start 1 ≤
    ((2 : ℝ) ^ 2)⁻¹ *
      (completedJumpEnergyCap 0 residueControlZeroObservable ω start + 5 +
        2 * Real.sqrt ((2 * correctedCoordinateSecondMomentEnvelope 0
          residueControlZeroObservable ω start 2 + 2 * 5) * 5)) := by
  have h := quenchedIntegratedNormalizedCurrentResidue_le_envelope
    (T := (2 : ℝ)) (by norm_num) 2 0 residueControlZeroObservable
      ω start (q := (1 : ℝ≥0)) (by norm_num)
  simpa only [quenchedIntegratedNormalizedCurrentResidue,
    normalizedCurrentResidueEnvelope, unfinishedJumpL2Bound_residueControlZeroObservable,
    physicalRawHorizon_two_one] using h

/-- The explicit dyadic envelope is strictly positive on either axis.  This
is a lower bound on the budget, not a lower bound on the actual residue. -/
theorem zeroObservable_dyadic_envelope_pos
    (i : Axis) (ω : Environment) (start : Lattice) :
    0 < normalizedCurrentResidueEnvelope 2 2 i
      residueControlZeroObservable ω start 1 := by
  unfold normalizedCurrentResidueEnvelope
  rw [unfinishedJumpL2Bound_residueControlZeroObservable]
  have hE := completedJumpEnergyCap_nonneg i residueControlZeroObservable ω start
  have hsqrt := Real.sqrt_nonneg ((2 * correctedCoordinateSecondMomentEnvelope i
    residueControlZeroObservable ω start (physicalRawHorizon 2 1) + 2 * 5) * 5)
  have hfactor : 0 < ((2 : ℝ) ^ 2)⁻¹ := by positivity
  exact mul_pos hfactor (by positivity)

/-- Both-axis dyadic budget is nonzero, with no zero or constant planar field
used to make the main theorem vacuous. -/
theorem zeroObservable_dyadic_both_axis_envelope_pos
    (ω : Environment) (start : Lattice) :
    0 < ∑ i : Axis, normalizedCurrentResidueEnvelope 2 2 i
      (zeroObservableResidueFamily i) ω start 1 := by
  rw [Fin.sum_univ_two]
  exact add_pos
    (zeroObservable_dyadic_envelope_pos 0 ω start)
    (zeroObservable_dyadic_envelope_pos 1 ω start)

end

end SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridgeClient
