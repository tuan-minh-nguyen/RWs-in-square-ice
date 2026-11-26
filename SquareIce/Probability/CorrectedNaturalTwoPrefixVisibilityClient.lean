/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalTwoPrefixVisibility
import SquareIce.Probability.CorrectedNaturalJointCorrectorCollision

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# An admissible order-swap client for two-prefix visibility

At the explicit three-periodic collision environment, started at `(2, 1)`, the
ordered choices east/south and south/east are both admissible at rate one and
have the same final displacement. On a clock whose second arrival is exactly
the horizon, their old first-gap/initial/terminal corrector data coincide.
The intermediate corrector marks are nevertheless different: `0` after east
and `-2` after south. The two-prefix observation separates the branches and
reconstructs both real-time pasts exactly.

The terminal-data collision is only a collision of that projection: it is not
claimed that the whole original corrected paths coincide. Nor does the new
observation repair the old unenriched filtration or its null-visibility gate.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalTwoPrefixVisibilityClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.TorusLimit
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalJointPrefixVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalJointCorrectorCollision
open SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibility
open SquareIce.FullPlaneWalk.CorrectedNaturalTwoPrefixVisibility

/-- Starting vertex of the admissible east/south order swap. -/
def collisionTwoStart : Lattice := (2, 1)

/-- East followed by south, with an arbitrary fixed continuation. -/
def eastSouthTwoPath : ℕ → Choice
  | 0 => collisionEast
  | 1 => collisionSouth
  | _ => collisionEast

/-- South followed by east, with the same continuation. -/
def southEastTwoPath : ℕ → Choice
  | 0 => collisionSouth
  | 1 => collisionEast
  | _ => collisionEast

/-- A concrete good clock with arrival times `n/2`. -/
def halfTwoPrefixClock : RateTwoClockSpace := fun _ => 1 / 2

/-- The east/south two-step sample. -/
def eastSouthTwoSample : QuenchedSpace := (halfTwoPrefixClock, eastSouthTwoPath)

/-- The south/east two-step sample. -/
def southEastTwoSample : QuenchedSpace := (halfTwoPrefixClock, southEastTwoPath)

lemma good_halfTwoPrefixClock : GoodRateTwoGaps halfTwoPrefixClock where
  positive _ := by norm_num [halfTwoPrefixClock]
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * t)
    refine ⟨n, ?_⟩
    simp only [arrivalTime, halfTwoPrefixClock, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    norm_num at *
    linarith

/-- The second arrival is exactly time one and the third is later. -/
lemma halfTwoPrefixClock_mem_good_two (C : ℕ → Choice) :
    (halfTwoPrefixClock, C) ∈ goodRealTimeStratum 1 2 := by
  refine ⟨?_, good_halfTwoPrefixClock⟩
  norm_num [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    halfTwoPrefixClock, arrivalTime, Finset.sum_range_succ]

lemma eastSouthTwoSample_mem_good_two :
    eastSouthTwoSample ∈ goodRealTimeStratum 1 2 :=
  halfTwoPrefixClock_mem_good_two eastSouthTwoPath

lemma southEastTwoSample_mem_good_two :
    southEastTwoSample ∈ goodRealTimeStratum 1 2 :=
  halfTwoPrefixClock_mem_good_two southEastTwoPath

/-- Both orderings really occur in the outgoing square-ice dynamics: every
required local directed edge has rate one. -/
theorem orderSwap_branches_have_rate_one :
    currentRate collisionEnvironment collisionTwoStart collisionEast = 1 ∧
      currentRate collisionEnvironment collisionTwoStart collisionSouth = 1 ∧
      currentRate collisionEnvironment (3, 1) collisionSouth = 1 ∧
      currentRate collisionEnvironment (2, 0) collisionEast = 1 := by
  have hE : arrow 0 collisionEnvironment (2, 1) = 1 := by decide
  have hS : arrow 1 collisionEnvironment (2, 0) = -1 := by decide
  have hES : arrow 1 collisionEnvironment (3, 0) = -1 := by decide
  have hSE : arrow 0 collisionEnvironment (2, 0) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [currentRate, currentForwardRate, collisionEast, collisionTwoStart, hE]
  · norm_num [currentRate, currentBackwardRate, collisionSouth, collisionTwoStart,
      InfiniteVolume.step, hS]
  · norm_num [currentRate, currentBackwardRate, collisionSouth,
      InfiniteVolume.step, hES]
  · norm_num [currentRate, currentForwardRate, collisionEast, hSE]

/-- The two orderings have the same two-step displacement. -/
lemma orderSwap_displacement :
    displacement collisionTwoStart eastSouthTwoPath 2 =
      displacement collisionTwoStart southEastTwoPath 2 := by
  norm_num [displacement_succ, displacement_zero, collisionTwoStart,
    eastSouthTwoPath, southEastTwoPath, collisionEast, collisionSouth,
    spatialJump, InfiniteVolume.step]

lemma environmentSeen_eastSouth_one :
    environmentSeen collisionEnvironment collisionTwoStart eastSouthTwoPath 1 =
      translate (3, 1) collisionEnvironment := by
  norm_num [environmentSeen, walkState, collisionTwoStart, eastSouthTwoPath,
    collisionEast, spatialJump, InfiniteVolume.step]

lemma environmentSeen_southEast_one :
    environmentSeen collisionEnvironment collisionTwoStart southEastTwoPath 1 =
      translate (2, 0) collisionEnvironment := by
  norm_num [environmentSeen, walkState, collisionTwoStart, southEastTwoPath,
    collisionSouth, spatialJump, InfiniteVolume.step]

lemma collision_observable_three_one :
    collisionObservable.toFun (translate (3, 1) collisionEnvironment) = 0 := by
  have h0 : arrow 0 collisionEnvironment (3, 1) = -1 := by decide
  have h1 : arrow 1 collisionEnvironment (3, 1) = 1 := by decide
  have h2 : arrow 0 collisionEnvironment (3, 2) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

lemma collision_observable_two_zero :
    collisionObservable.toFun (translate (2, 0) collisionEnvironment) = -2 := by
  have h0 : arrow 0 collisionEnvironment (2, 0) = 1 := by decide
  have h1 : arrow 1 collisionEnvironment (2, 0) = -1 := by decide
  have h2 : arrow 0 collisionEnvironment (2, 1) = 1 := by decide
  simp only [collisionObservable, arrow_translate]
  norm_num [h0, h1, h2]

/-- The actual intermediate corrector observations are nonzero-corrector data,
and differ between the two branches. -/
theorem orderSwap_middle_corrector_marks :
    (twoPrefixCorrectorData collisionObservable collisionEnvironment collisionTwoStart
      eastSouthTwoSample).2.2.1.2 = 0 ∧
    (twoPrefixCorrectorData collisionObservable collisionEnvironment collisionTwoStart
      southEastTwoSample).2.2.1.2 = -2 := by
  change collisionObservable.toFun
      (environmentSeen collisionEnvironment collisionTwoStart eastSouthTwoPath 1) = 0 ∧
    collisionObservable.toFun
      (environmentSeen collisionEnvironment collisionTwoStart southEastTwoPath 1) = -2
  rw [environmentSeen_eastSouth_one, environmentSeen_southEast_one,
    collision_observable_three_one, collision_observable_two_zero]
  exact ⟨rfl, rfl⟩

/-- On the good two-arrival stratum, the old observation retains the same
initial/terminal data on both order-swapped branches. -/
theorem orderSwap_horizonCorrectorData_eq :
    horizonCorrectorData collisionObservable collisionEnvironment collisionTwoStart 1
      eastSouthTwoSample =
    horizonCorrectorData collisionObservable collisionEnvironment collisionTwoStart 1
      southEastTwoSample := by
  calc
    _ = terminalMarkProjection (twoPrefixCorrectorData collisionObservable
        collisionEnvironment collisionTwoStart eastSouthTwoSample) :=
      (terminalMarkProjection_eq_horizonCorrectorData collisionObservable
        collisionEnvironment collisionTwoStart eastSouthTwoSample_mem_good_two).symm
    _ = terminalMarkProjection (twoPrefixCorrectorData collisionObservable
        collisionEnvironment collisionTwoStart southEastTwoSample) :=
      terminalMarkProjection_eq_of_displacement_two collisionObservable
        collisionEnvironment collisionTwoStart halfTwoPrefixClock
        eastSouthTwoPath southEastTwoPath orderSwap_displacement
    _ = _ := terminalMarkProjection_eq_horizonCorrectorData collisionObservable
      collisionEnvironment collisionTwoStart southEastTwoSample_mem_good_two

/-- Their actual two-arrival pasts are different already in the first (and in
particular in the ordered pair of) directed choices. -/
theorem orderSwap_realTimePast_ne :
    realTimePast 1 eastSouthTwoSample ≠ realTimePast 1 southEastTwoSample := by
  intro h
  have hc := congrArg (fun p : RealTimePastData 1 => p.2 ⟨0, by simp⟩) h
  simp only [realTimePast, frestrictLe_apply] at hc
  norm_num [eastSouthTwoSample, southEastTwoSample, eastSouthTwoPath,
    southEastTwoPath, collisionEast, collisionSouth] at hc

/-- No decoder from only the old first-gap/initial/terminal mark data can
recover both strict two-arrival pasts. This says nothing about a decoder that
also uses the original corrected path. -/
theorem no_orderSwap_terminalData_twoPrefixDecoder
    (reconstruct : HorizonCorrectorData → RealTimePastData 1)
    (hES : reconstruct (horizonCorrectorData collisionObservable collisionEnvironment
      collisionTwoStart 1 eastSouthTwoSample) = realTimePast 1 eastSouthTwoSample)
    (hSE : reconstruct (horizonCorrectorData collisionObservable collisionEnvironment
      collisionTwoStart 1 southEastTwoSample) = realTimePast 1 southEastTwoSample) : False := by
  apply orderSwap_realTimePast_ne
  rw [← hES, ← hSE, orderSwap_horizonCorrectorData_eq]

/-- The enlarged paths are distinguished, and each reconstructs its own full
strict two-arrival past. -/
theorem orderSwap_enriched_observations_ne_and_reconstruct :
    twoPrefixCorrectorMarkedPath collisionObservable collisionEnvironment
      collisionTwoStart 1 eastSouthTwoSample ≠
    twoPrefixCorrectorMarkedPath collisionObservable collisionEnvironment
      collisionTwoStart 1 southEastTwoSample ∧
    twoPrefixPastObservation (twoPrefixCorrectorMarkedPath collisionObservable
      collisionEnvironment collisionTwoStart 1 eastSouthTwoSample).2 =
        realTimePast 1 eastSouthTwoSample ∧
    twoPrefixPastObservation (twoPrefixCorrectorMarkedPath collisionObservable
      collisionEnvironment collisionTwoStart 1 southEastTwoSample).2 =
        realTimePast 1 southEastTwoSample := by
  have hES := twoPrefixCorrectorMarkedPath_pastObservation_eq_realTimePast
    collisionObservable collisionEnvironment collisionTwoStart eastSouthTwoSample_mem_good_two
  have hSE := twoPrefixCorrectorMarkedPath_pastObservation_eq_realTimePast
    collisionObservable collisionEnvironment collisionTwoStart southEastTwoSample_mem_good_two
  refine ⟨?_, hES, hSE⟩
  intro h
  apply orderSwap_realTimePast_ne
  calc
    realTimePast 1 eastSouthTwoSample =
        twoPrefixPastObservation (twoPrefixCorrectorMarkedPath collisionObservable
          collisionEnvironment collisionTwoStart 1 eastSouthTwoSample).2 := hES.symm
    _ = twoPrefixPastObservation (twoPrefixCorrectorMarkedPath collisionObservable
          collisionEnvironment collisionTwoStart 1 southEastTwoSample).2 := by rw [h]
    _ = realTimePast 1 southEastTwoSample := hSE

end

end SquareIce.FullPlaneWalk.CorrectedNaturalTwoPrefixVisibilityClient
