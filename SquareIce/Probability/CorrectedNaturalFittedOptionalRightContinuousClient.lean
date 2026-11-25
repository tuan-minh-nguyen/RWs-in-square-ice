/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalFittedOptionalRightContinuous
import SquareIce.Probability.CorrectedNaturalFittedOptionalCountableClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Concrete raw-exit clients of the fitted optional-limit criterion

Constant positive clock gaps make the actual raw first exit at radius `1/2`
equal to every desired positive time.  Thus the capped raw exit is a concrete
non-dyadic, arbitrarily-valued stopping time, not a countable-range example.

The diagonal client retains the full compensated square and its nonzero
initial-stratum occupation value.  Projected-residue right continuity is an
explicit premise.  Reconstruction proves occupation continuity only AE; the
implication to arbitrary optional sampling still asks for the pointwise path
version required by progressive measurability.  No null-set modification or
universal square-ice reconstruction is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuousClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrementClient
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupationClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquareClient
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuous
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

/-- Every unit-step skeleton exits the radius-one-half ball at step one. -/
theorem rawFirstExit_one_half_of_unitStep (start : Lattice) (C : ℕ → Choice) :
    rawFirstExit (1 / 2) start C = ((1 : ℕ) : WithTop ℕ) := by
  have hnorm : ‖SquareIce.euclideanEmbed (displacement start C 1)‖ = 1 := by
    have h := unitStep_increment_norm (isUnitStepPath_displacement start C) 0
    simpa [displacement_zero, SquareIce.euclideanEmbed_zero] using h
  rw [rawFirstExit_eq_coe_iff]
  constructor
  · rw [hnorm]
    norm_num
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    simp [displacement_zero, SquareIce.euclideanEmbed_zero]

/-- A constant strictly positive clock-gap sequence is on the good clock
fibre; no exponential-law calculation is involved. -/
theorem goodRateTwoGaps_const_of_pos {r : ℝ} (hr : 0 < r) :
    GoodRateTwoGaps (fun _ : ℕ => r) where
  positive _ := hr
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
    have hnr : t < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    refine ⟨n, ?_⟩
    simp only [arrivalTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

/-- The actual raw exit takes every positive value on an explicit
constant-gap clock and an arbitrary unit-step skeleton. -/
theorem constantGap_rawFirstExitRealTime_one_half
    (r : ℝ≥0) (hr : 0 < r) (start : Lattice) (C : ℕ → Choice) :
    rawFirstExitRealTime (1 / 2) start ((fun _ : ℕ => (r : ℝ)), C) =
      (r : WithTop ℝ≥0) := by
  have hg : GoodRateTwoGaps (fun _ : ℕ => (r : ℝ)) :=
    goodRateTwoGaps_const_of_pos (by exact_mod_cast hr)
  rw [rawFirstExitRealTime_of_good_succ (1 / 2) start
    ((fun _ : ℕ => (r : ℝ)), C) 0 hg (by simpa using rawFirstExit_one_half_of_unitStep start C)]
  simp only [arrivalTime_zero]
  exact congrArg (fun q : ℝ≥0 => (q : WithTop ℝ≥0))
    (show Real.toNNReal (r : ℝ) = r from Real.toNNReal_coe)

/-- Capping preserves every positive value below the horizon. -/
theorem constantGap_rawFirstExitRealTime_one_half_min_const
    {r T : ℝ≥0} (hr : 0 < r) (hrT : r ≤ T) (start : Lattice) (C : ℕ → Choice) :
    min (rawFirstExitRealTime (1 / 2) start ((fun _ : ℕ => (r : ℝ)), C))
      (T : WithTop ℝ≥0) = (r : WithTop ℝ≥0) := by
  rw [constantGap_rawFirstExitRealTime_one_half r hr start C]
  exact min_eq_left (WithTop.coe_le_coe.mpr hrT)

/-- A concrete non-dyadic value, rather than a countable dyadic-ceiling
value, of the capped raw exit. -/
theorem nonDyadic_rawExitCap_client (start : Lattice) (C : ℕ → Choice) :
    min (rawFirstExitRealTime (1 / 2) start
      ((fun _ : ℕ => ((1 / 3 : ℝ≥0) : ℝ)), C)) ((1 : ℝ≥0) : WithTop ℝ≥0) =
      ((1 / 3 : ℝ≥0) : WithTop ℝ≥0) := by
  refine constantGap_rawFirstExitRealTime_one_half_min_const
    (r := 1 / 3) (T := 1) (by norm_num) ?_ start C
  exact_mod_cast (show (1 : ℝ) / 3 ≤ 1 by norm_num)

/-- The capped actual raw exit on the diagonal reconstruction client. -/
noncomputable def diagonalRawExitCap (start : Lattice) (T : ℝ≥0) :
    QuenchedSpace → WithTop ℝ≥0 := fun z =>
  min (rawFirstExitRealTime (1 / 2) start z) (T : WithTop ℝ≥0)

theorem isStoppingTime_diagonalRawExitCap (start : Lattice) (T : ℝ≥0) :
    IsStoppingTime (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start) (diagonalRawExitCap start T) := by
  exact isStoppingTime_rawFirstExitRealTime_min_const_jointCorrectedNatural_of_reconstruction
    (by norm_num) exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start) T

theorem diagonalRawExitCap_le (start : Lattice) (T : ℝ≥0) (z : QuenchedSpace) :
    diagonalRawExitCap start T z ≤ (T : WithTop ℝ≥0) := min_le_right _ _

/-- The regular reconstructed diagonal occupation version has a genuine
arbitrary-raw-exit conclusion as soon as its two explicit pointwise
right-continuity inputs are present.  The AE occupation regularity and the
nonzero initial physical occupation are also returned for the same version.
In particular, the statement does not confuse AE continuity with the
pointwise progressive-version condition. -/
theorem exists_diagonal_fittedOptional_rawExitCap_obstruction_client
    {i : Axis} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s)
    (hPcont : ∀ z t, ContinuousWithinAt
      (fun u => jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start u z) (Set.Ici t) t) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start) A ∧
      (∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        Continuous (fun u => A u z)) ∧
      ((∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t) →
        stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start A) (diagonalRawExitCap start 1) =ᵐ[
            independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
          (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
            fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A 1 |
                (isStoppingTime_diagonalRawExitCap start 1).measurableSpace] ∧
        UniformIntegrable
          (fun (τ : JointCorrectedNaturalBoundedStoppingTime
            exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1)
            (z : QuenchedSpace) => stoppedValue (fittedCompensatedSquareProcess i
              exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A) τ.1 z)
          1 (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)) ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        z ∈ goodRealTimeStratum 1 0 →
          Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z i) -
            fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A 1 z -
            jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z = 1 ∧
          0 < Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z i) -
            fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A 1 z -
            jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z := by
  obtain ⟨A, hApred, hAversion, _hKint, _hKmart, _hincrement, hreg⟩ :=
    exists_predictable_regular_fittedCompensatedSquare R
  have hAcont_ae : ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      Continuous (fun u => A u z) := hreg.mono fun _ hz => hz.2.1
  have hoptional : (∀ z t, ContinuousWithinAt (fun u => A u z) (Set.Ici t) t) →
      stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start A) (diagonalRawExitCap start 1) =ᵐ[
          independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
          fittedCompensatedSquareProcess i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start A 1 |
              (isStoppingTime_diagonalRawExitCap start 1).measurableSpace] ∧
      UniformIntegrable
        (fun (τ : JointCorrectedNaturalBoundedStoppingTime
          exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 1)
          (z : QuenchedSpace) => stoppedValue (fittedCompensatedSquareProcess i
            exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A) τ.1 z)
        1 (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
    intro hAcont
    exact ⟨stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_arbitrary_of_rightContinuous
        i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A
        hApred hAversion hAcont hPcont (isStoppingTime_diagonalRawExitCap start 1)
        (diagonalRawExitCap_le start 1),
      uniformIntegrable_stoppedValue_fittedCompensatedSquareProcess_arbitrary_of_rightContinuous
        i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A
        hApred hAversion hAcont hPcont 1⟩
  refine ⟨A, hApred, hAcont_ae, hoptional, ?_⟩
  filter_upwards [hreg] with z hz hzstratum
  rcases hz with ⟨hAll, _hcontinuous, _hzero, _hmonotone, _hlocal,
    _hvariation, _hcap, _hnorm⟩
  have hdecomp :
      Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z i) -
        fittedCompensatedSquareProcess i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start A 1 z -
        jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start 1 z = A 1 z := by
    unfold fittedCompensatedSquareProcess
    ring
  have hA := predictableOccupationVersion_eq_initialStratum_of_consistent hAll hzstratum
  rw [diagonal_initialPhysicalJumpSecondMoment] at hA
  norm_num at hA
  exact ⟨hdecomp.trans hA, by rw [hdecomp, hA]; norm_num⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalRightContinuousClient
