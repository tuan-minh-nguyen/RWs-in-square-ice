/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalCompletedRegularCovariation
import SquareIce.Probability.DiagonalArrowDeterministicCovariation
import SquareIce.Probability.PhysicalCorrectedTerminalRealMoment

/-!
# Completed regular covariation without strict-prefix reconstruction

The native nonconstant diagonal-arrow model has two seemingly conflicting
features: its literal and projected occupations both have the same
deterministic linear version, while its one-axis strict-prefix information
cannot be reconstructed from the corrected path. This file proves the two
premises actually consumed by the completed regular-covariation theorem
directly, and assembles its conclusion for this model.

This is a native diagnostic client, not the intended square-ice realization.
It does not construct `CorrectedNaturalPrefixReconstruction`, prove a general
projection identity, establish a bracket limit, or infer QIP.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalArrowCompletedRegularClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalCompletedRegularCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariation
open SquareIce.FullPlaneWalk.PhysicalCorrectedTerminalRealMoment

set_option autoImplicit false

/-- The local arrow is a real-valued complex observable on every environment. -/
theorem realValuedObservable_diagonalArrow :
    RealValuedObservable diagonalArrowObservable := by
  intro η
  simp [diagonalArrowObservable]

/-- Every realized corrected coordinate on the diagonal-arrow model is real,
including both continuous-drift and raw spatial terms. -/
theorem diagonalArrow_realizedCorrectedVectorProcess_im (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) (k : Axis) :
    (realizedCorrectedVectorProcess diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start t z k).im = 0 := by
  exact im_continuousCorrectedProcess_of_realValued
    realValuedObservable_diagonalArrow (realizedJumpClock z.1) k
    exitVisibilityDiagonalEnvironment start z.2 (t : ℝ)

/-- On the completed law, projection and literal occupation agree at each
fixed time. The proof goes through their common deterministic version and
uses no strict-prefix reconstruction. -/
theorem jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_diagonalArrow
    (i j : Axis) (start : Lattice) (t : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start t =ᵐ[
      completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fixedTimeHermitianOccupation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start t := by
  change jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start t =ᵐ[
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
    fixedTimeHermitianOccupation i j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start t
  exact (jointNaturalHermitianOccupationProjection_diagonalEnvironment
    i j start t).trans (ae_fixedTimeHermitianOccupation_diagonalEnvironment
      i j start t).symm

/-- The all-axis premise family used by the completed regular package. -/
theorem diagonalArrow_completed_projection_family (start : Lattice) :
    ∀ (i j : Axis) (t : ℝ≥0),
      jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t =ᵐ[
        completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        fixedTimeHermitianOccupation i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t := by
  intro i j t
  exact jointNaturalHermitianOccupationProjection_eq_fixedTime_completed_diagonalArrow
    i j start t

/-- The literal symmetric real covariation has the explicit diagonal rate
`(a ^ 2)⁻¹ * t` and zero off-diagonal rate. Both ordered Hermitian
occupations are retained in the calculation. -/
theorem normalizedRealCovariation_diagonalArrow_ae_eq (a : ℝ)
    (i j : Axis) (start : Lattice) (t : ℝ≥0) :
    normalizedRealCovariation a i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start t =ᵐ[
      completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun _ => if i = j then (a ^ 2)⁻¹ * (t : ℝ) else 0 := by
  change normalizedRealCovariation a i j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start t =ᵐ[
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start] _
  filter_upwards [ae_fixedTimeHermitianOccupation_diagonalEnvironment i j start t,
    ae_fixedTimeHermitianOccupation_diagonalEnvironment j i start t] with z hij hji
  simp only [normalizedRealCovariation, hij, hji, diagonalArrowLinearCovariation,
    diagonalArrowOccupationRate_apply]
  by_cases h : i = j
  · subst j
    simp [normalizedRealPartMap]
    ring
  · have h' : j ≠ i := Ne.symm h
    simp [normalizedRealPartMap, h, h']

/-- The completed regular covariation package is available on this native
nonconstant observable despite the independently proved absence of all-time
one-axis strict-prefix reconstruction. -/
theorem diagonalArrow_regularCompleted_package (a : ℝ) (start : Lattice) :
    ∀ i j : Axis,
      (∀ t : ℝ≥0, Integrable (normalizedRealCovariation a i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start t)
        (completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start)) ∧
      IsStronglyPredictable (completedJointCorrectedNaturalFiltration diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start)
        (normalizedRealCovariation a i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start) ∧
      (∀ z : QuenchedSpace, LocallyBoundedVariationOn
        (fun t : ℝ≥0 => normalizedRealCovariation a i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t z) Set.univ) ∧
      (∀ z : QuenchedSpace, Continuous
        (fun t : ℝ≥0 => normalizedRealCovariation a i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t z)) ∧
      (∀ z : QuenchedSpace, normalizedRealCovariation a i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start 0 z = 0) ∧
      (∀ t : ℝ≥0, normalizedRealCovariation a i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start t =ᵐ[
          completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        normalizedProjectedRealCovariation a i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t) ∧
      Martingale (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t z i).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start t z j).re) -
        normalizedRealCovariation a i j diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start t z)
        (completedJointCorrectedNaturalFiltration diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start)
        (completedIndependentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  intro i j
  obtain ⟨hint, hpred, hbv, hcont, hzero, hversion⟩ :=
    normalizedRealCovariation_regularCompleted_package_of_projection a diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start (diagonalArrow_completed_projection_family start) i j
  exact ⟨hint, hpred, hbv, hcont, hzero, hversion,
    martingale_normalizedRealCovariation_completed_of_projection diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start a
      (diagonalArrow_realizedCorrectedVectorProcess_im start)
      (diagonalArrow_completed_projection_family start) i j⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalArrowCompletedRegularClient
