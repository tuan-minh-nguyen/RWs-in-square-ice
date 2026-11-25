/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalFittedOptionalCountable
import SquareIce.Probability.CorrectedNaturalFittedCompensatedSquareClient
import SquareIce.Probability.CorrectedNaturalRawExitVisibilityClient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# A nonzero two-time client of countable optional compensation

On an observed raw-exit event at `s`, `laterOnRawExitEvent` selects the later
time `t`; off that event it selects `s`.  This is a genuine two-valued stopping
time for the reconstructing joint corrected-natural filtration.  The concrete
diagonal client uses times one and two and retains the complete compensated
square and the stopped projected defect in its nonzero initial-stratum
calculation.  Prefix reconstruction remains an explicit premise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountableClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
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
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountable

/-- Select `t` on the raw-exit event observed by `s`, and `s` otherwise. -/
noncomputable def laterOnRawExitEvent
    (a : ℝ) (start : Lattice) (s t : ℝ≥0) (z : QuenchedSpace) : WithTop ℝ≥0 := by
  classical
  exact (realizedRawExitEvent a start s).piecewise
    (fun _ => (t : WithTop ℝ≥0)) (fun _ => (s : WithTop ℝ≥0)) z

/-- This event-dependent two-time map is jointly optional whenever the raw
exit is visible by the explicit reconstruction. -/
theorem isStoppingTime_laterOnRawExitEvent_of_reconstruction
    {a : ℝ} (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IsStoppingTime (jointCorrectedNaturalFiltration F ω start)
      (laterOnRawExitEvent a start s t) := by
  classical
  have hB : MeasurableSet[jointCorrectedNaturalFiltration F ω start s]
      (realizedRawExitEvent a start s) :=
    measurableSet_realizedRawExitEvent_jointCorrectedNatural_of_reconstruction
      F ω start v h a s
  exact (isStoppingTime_const (jointCorrectedNaturalFiltration F ω start) t).piecewise_of_le
    (isStoppingTime_const (jointCorrectedNaturalFiltration F ω start) s)
    (fun _ => WithTop.coe_le_coe.mpr hst) (fun _ => le_rfl) hB

/-- The selected time is bounded by the later endpoint. -/
theorem laterOnRawExitEvent_le
    (a : ℝ) (start : Lattice) {s t : ℝ≥0} (hst : s ≤ t) (z : QuenchedSpace) :
    laterOnRawExitEvent a start s t z ≤ (t : WithTop ℝ≥0) := by
  classical
  by_cases hz : z ∈ realizedRawExitEvent a start s
  · simp only [laterOnRawExitEvent, Set.piecewise, if_pos hz]
    exact le_rfl
  · simp only [laterOnRawExitEvent, Set.piecewise, if_neg hz]
    exact WithTop.coe_le_coe.mpr hst

/-- Its range is contained in the explicit two-element set `{t,s}`. -/
theorem countable_range_laterOnRawExitEvent
    (a : ℝ) (start : Lattice) (s t : ℝ≥0) :
    (Set.range (laterOnRawExitEvent a start s t)).Countable := by
  classical
  refine ((Set.finite_singleton (s : WithTop ℝ≥0)).insert
    (t : WithTop ℝ≥0)).countable.mono ?_
  rintro x ⟨z, rfl⟩
  by_cases hz : z ∈ realizedRawExitEvent a start s
  · simp only [laterOnRawExitEvent, Set.piecewise, if_pos hz, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact Or.inl trivial
  · simp only [laterOnRawExitEvent, Set.piecewise, if_neg hz, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact Or.inr trivial

/-- Package the two-valued optional time in the exact countable bounded
carrier consumed by the compensated-square UI theorem. -/
noncomputable def laterOnRawExitEvent_countable
    {a : ℝ} (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (v : Axis → ℂ)
    (h : ZeroCorrectorConstantDriftReconstruction F ω start v)
    {s t : ℝ≥0} (hst : s ≤ t) :
    JointCorrectedNaturalCountableBoundedStoppingTime F ω start t :=
  ⟨laterOnRawExitEvent a start s t,
    isStoppingTime_laterOnRawExitEvent_of_reconstruction F ω start v h hst,
    laterOnRawExitEvent_le a start hst,
    countable_range_laterOnRawExitEvent a start s t⟩

/-- The actual diagonal-model two-time map: radius `1/2`, observation time
one, later time two. -/
noncomputable def diagonalExitEventTwoTime (start : Lattice) :
    QuenchedSpace → WithTop ℝ≥0 :=
  laterOnRawExitEvent (1 / 2) start 1 2

/-- The diagonal two-time map is optional on the literal joint filtration. -/
theorem isStoppingTime_diagonalExitEventTwoTime (start : Lattice) :
    IsStoppingTime (jointCorrectedNaturalFiltration exitVisibilityZeroObservable
      exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) :=
  isStoppingTime_laterOnRawExitEvent_of_reconstruction
    exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start
    exitVisibilityDiagonalDrift (diagonal_zeroCorrector_reconstruction start)
    (by norm_num)

/-- Its horizon-two bound and two-element range are explicit. -/
theorem diagonalExitEventTwoTime_spec (start : Lattice) :
    (∀ z, diagonalExitEventTwoTime start z ≤ ((2 : ℝ≥0) : WithTop ℝ≥0)) ∧
      (Set.range (diagonalExitEventTwoTime start)).Countable :=
  ⟨laterOnRawExitEvent_le (1 / 2) start (by norm_num),
    countable_range_laterOnRawExitEvent (1 / 2) start 1 2⟩

/-- On the observed exit event the selected time is exactly two. -/
@[simp] theorem diagonalExitEventTwoTime_of_mem
    (start : Lattice) (z : QuenchedSpace)
    (hz : z ∈ realizedRawExitEvent (1 / 2) start 1) :
    diagonalExitEventTwoTime start z = ((2 : ℝ≥0) : WithTop ℝ≥0) := by
  classical
  simp only [diagonalExitEventTwoTime, laterOnRawExitEvent, Set.piecewise, one_div]
  rw [if_pos (by simpa only [one_div] using hz)]

/-- Off the observed exit event the selected time is exactly one. -/
@[simp] theorem diagonalExitEventTwoTime_of_notMem
    (start : Lattice) (z : QuenchedSpace)
    (hz : z ∉ realizedRawExitEvent (1 / 2) start 1) :
    diagonalExitEventTwoTime start z = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
  classical
  simp only [diagonalExitEventTwoTime, laterOnRawExitEvent, Set.piecewise, one_div]
  rw [if_neg (by simpa only [one_div] using hz)]

/-- A single occupation version gives countable optional sampling, the full
bounded countable-optional UI family, and nonzero physical evaluations on both
branches of the diagonal two-time map.  On the exit-event branch the remaining
occupation on the zero-arrival stratum is `2`; off that event it is `1`.
The stopped projected defect is subtracted, not set to zero. -/
theorem exists_diagonal_fittedOptional_twoTime_initialStratum
    {i : Axis} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i
      exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i
        exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start) A ∧
      stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) =ᵐ[
          independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[
          fittedCompensatedSquareProcess i exitVisibilityZeroObservable
            exitVisibilityDiagonalEnvironment start A 2 |
              (isStoppingTime_diagonalExitEventTwoTime start).measurableSpace] ∧
      UniformIntegrable
        (fun (τ : JointCorrectedNaturalCountableBoundedStoppingTime
          exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start 2)
          (z : QuenchedSpace) => stoppedValue (fittedCompensatedSquareProcess i
            exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A) τ.1 z)
        1 (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) ∧
      ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
        (z ∈ realizedRawExitEvent (1 / 2) start 1 → z ∈ goodRealTimeStratum 2 0 →
          Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 2 z i) -
            stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) z -
            stoppedValue (jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) z = 2 ∧
          0 < Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 2 z i) -
            stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) z -
            stoppedValue (jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) z) ∧
        (z ∉ realizedRawExitEvent (1 / 2) start 1 → z ∈ goodRealTimeStratum 1 0 →
          Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z i) -
            stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) z -
            stoppedValue (jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) z = 1 ∧
          0 < Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start 1 z i) -
            stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) z -
            stoppedValue (jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
              exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) z) := by
  obtain ⟨A, hApred, hAversion, _hKint, _hKmart, _hincrement, hreg⟩ :=
    exists_predictable_regular_fittedCompensatedSquare R
  have hτ := isStoppingTime_diagonalExitEventTwoTime start
  have hτT := (diagonalExitEventTwoTime_spec start).1
  have hτcount := (diagonalExitEventTwoTime_spec start).2
  refine ⟨A, hApred,
    stoppedValue_fittedCompensatedSquareProcess_ae_eq_condExp_countable
      i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A
      hApred hAversion hτ hτT hτcount,
    uniformIntegrable_stoppedValue_fittedCompensatedSquareProcess_countable
      i exitVisibilityZeroObservable exitVisibilityDiagonalEnvironment start A
      hApred hAversion 2, ?_⟩
  filter_upwards [hreg] with z hz
  rcases hz with ⟨hAll, _hcontinuous, _hzero, _hmonotone, _hlocal,
    _hvariation, _hcap, _hnorm⟩
  have hdecomp (u : ℝ≥0)
      (hu : diagonalExitEventTwoTime start z = (u : WithTop ℝ≥0)) :
      Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start u z i) -
        stoppedValue (fittedCompensatedSquareProcess i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start A) (diagonalExitEventTwoTime start) z -
        stoppedValue (jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
          exitVisibilityDiagonalEnvironment start) (diagonalExitEventTwoTime start) z = A u z := by
    unfold stoppedValue
    rw [hu]
    change Complex.normSq (realizedCorrectedVectorProcess exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start u z i) -
      fittedCompensatedSquareProcess i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start A u z -
      jointNaturalCurrentResidueProjection i exitVisibilityZeroObservable
        exitVisibilityDiagonalEnvironment start u z = A u z
    unfold fittedCompensatedSquareProcess
    ring
  constructor
  · intro hzexit hzstratum
    have hu := diagonalExitEventTwoTime_of_mem start z hzexit
    have hvalue := (hdecomp 2 hu).trans
      (predictableOccupationVersion_eq_initialStratum_of_consistent hAll hzstratum)
    rw [diagonal_initialPhysicalJumpSecondMoment] at hvalue
    norm_num at hvalue
    exact ⟨hvalue, by rw [hvalue]; norm_num⟩
  · intro hzexit hzstratum
    have hu := diagonalExitEventTwoTime_of_notMem start z hzexit
    have hvalue := (hdecomp 1 hu).trans
      (predictableOccupationVersion_eq_initialStratum_of_consistent hAll hzstratum)
    rw [diagonal_initialPhysicalJumpSecondMoment] at hvalue
    norm_num at hvalue
    exact ⟨hvalue, by rw [hvalue]; norm_num⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalFittedOptionalCountableClient
