/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalCorrectorMarkedVisibility
import SquareIce.Probability.CorrectedNaturalJointCorrectorCollision

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Native collision client for corrector-marked first-prefix visibility

On the explicit three-periodic square-ice collision, the original two-axis
corrected paths agree on the good east/south one-arrival branches. Nevertheless
the terminal corrector marks are respectively `-3` and `-2`, and the enriched
observation reconstructs both distinct real-time pasts exactly. A prescribed-
east cylinder of nonzero quenched mass supplies a nontrivial live client.

No reconstruction theorem for the old unenriched corrected-natural observation
is asserted. The old positive-mass obstruction remains in force there.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibilityClient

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

private lemma collision_realizedCount_eq_one {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) : ClockBridge.realizedCount z.1 s = 1 := by
  rw [realizedCount_eq_of_good z.1 hz.2,
    ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hz.2]
  exact goodJumpClock_count_eq_of_quenchedStraddle z hz.2 hz.1

/-- The actual terminal corrector coordinates distinguish the two colliding
branches: east gives `-3`, while south gives `-2`. -/
theorem collision_terminal_corrector_marks {g : RateTwoClockSpace} {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    (hz : (g, C) ∈ goodRealTimeStratum 1 1) :
    (horizonCorrectorData collisionObservable collisionEnvironment 0 1 (g, C)).2.2.2 = -3 ∧
      (horizonCorrectorData collisionObservable collisionEnvironment 0 1 (g, D)).2.2.2 = -2 := by
  have hcountC := collision_realizedCount_eq_one hz
  simp only [horizonCorrectorData, hcountC]
  rw [environmentSeen_collision_east_one hC, environmentSeen_collision_south_one hD]
  exact ⟨collision_observable_east, collision_observable_south⟩

/-- In particular the new observation is not constant on the old collision. -/
theorem collision_terminal_corrector_marks_ne {g : RateTwoClockSpace} {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    (hz : (g, C) ∈ goodRealTimeStratum 1 1) :
    (horizonCorrectorData collisionObservable collisionEnvironment 0 1 (g, C)).2.2.2 ≠
      (horizonCorrectorData collisionObservable collisionEnvironment 0 1 (g, D)).2.2.2 := by
  rw [collision_terminal_corrector_marks hC hD hz |>.1,
    collision_terminal_corrector_marks hC hD hz |>.2]
  norm_num

/-- Exact first-prefix reconstruction on either live collision branch. -/
theorem collision_marked_firstPrefix {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 1) :
    firstJumpPastObservation
      (correctorMarkedPath collisionObservable collisionEnvironment 0 s z).2 = realTimePast 0 z :=
  correctorMarkedPath_firstJumpPastObservation_eq_realTimePast
    collisionObservable collisionEnvironment 0 hz

/-- The whole corrector-marked observations are unequal even though their old
corrected-path coordinates will be shown to coincide. -/
theorem collision_enriched_observation_ne {g : RateTwoClockSpace} {C D : ℕ → Choice}
    (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    (hz : (g, C) ∈ goodRealTimeStratum 1 1) :
    correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, C) ≠
      correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, D) := by
  intro h
  apply realTimePast_collision_ne g hC hD
  have hzD : (g, D) ∈ goodRealTimeStratum 1 1 := hz
  calc
    realTimePast 0 (g, C) = firstJumpPastObservation
        (correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, C)).2 :=
      (collision_marked_firstPrefix hz).symm
    _ = firstJumpPastObservation
        (correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, D)).2 := by
      rw [h]
    _ = realTimePast 0 (g, D) := collision_marked_firstPrefix hzD

/-- The exact positive-corrector collision survives in the old coordinate and
is resolved by the explicitly enlarged coordinate. -/
theorem collision_original_paths_eq_and_enriched_ne {g : RateTwoClockSpace}
    {C D : ℕ → Choice} (hC : C 0 = collisionEast) (hD : D 0 = collisionSouth)
    (hz : (g, C) ∈ goodRealTimeStratum 1 1) :
    jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, C) =
        jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, D) ∧
      correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, C) ≠
        correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, D) :=
  ⟨jointCorrectedPastPath_collision_on_good_one hC hD hz,
    collision_enriched_observation_ne hC hD hz⟩

/-- A nonzero-quenched-mass prescribed-east cylinder is a nontrivial client:
on every good clock in it the enriched first-prefix decoder is exact. -/
theorem collision_positive_east_cylinder_reconstruction :
    ∃ E : Set QuenchedSpace,
      independentQuenchedLaw collisionEnvironment 0 E ≠ 0 ∧
      ∀ z ∈ E, GoodRateTwoGaps z.1 →
        firstJumpPastObservation
          (correctorMarkedPath collisionObservable collisionEnvironment 0 1 z).2 =
            realTimePast 0 z := by
  refine ⟨collisionCylinder collisionEast (2 / 3) (3 / 4),
    measure_collisionCylinder_east_ne_zero (by norm_num) (by norm_num), ?_⟩
  intro z hzE hg
  apply collision_marked_firstPrefix
  exact mem_good_one_of_mem_collisionCylinder (by norm_num) hzE hg

/-- Decoder-independent concrete witnesses: both old corrected paths coincide,
the enriched observations differ, and each enriched observation reconstructs
its own different strict past. -/
theorem collision_good_witness_enriched_reconstruction :
    ∃ (g : RateTwoClockSpace) (C D : ℕ → Choice),
      C 0 = collisionEast ∧ D 0 = collisionSouth ∧
      jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, C) =
        jointCorrectedPastPath collisionObservable collisionEnvironment 0 1 (g, D) ∧
      correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, C) ≠
        correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, D) ∧
      firstJumpPastObservation
        (correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, C)).2 =
          realTimePast 0 (g, C) ∧
      firstJumpPastObservation
        (correctorMarkedPath collisionObservable collisionEnvironment 0 1 (g, D)).2 =
          realTimePast 0 (g, D) := by
  obtain ⟨g, C, D, hC, hD, hz⟩ := collision_good_witness
  have hzD : (g, D) ∈ goodRealTimeStratum 1 1 := hz
  exact ⟨g, C, D, hC, hD,
    (collision_original_paths_eq_and_enriched_ne hC hD hz).1,
    (collision_original_paths_eq_and_enriched_ne hC hD hz).2,
    collision_marked_firstPrefix hz, collision_marked_firstPrefix hzD⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCorrectorMarkedVisibilityClient
