/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The explicit clock and choice collisions are new native work.
-/
import SquareIce.Probability.CorrectedNaturalPrefixLoss

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Concrete lost clock and choice prefixes

On the unit-time one-arrival stratum, every positive constant gap `r` with
`r ≤ 1 < 2r` is good.  A vertical first step is invisible on axis zero.  The
nonconstant diagonal-arrow observable therefore gives the same nonconstant
corrected path `t ↦ -t` for two distinct first gaps, and also for the two
opposite vertical first choices.  Either collision independently contradicts
literal strict-prefix reconstruction.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss

/-- A vertical choice sequence; its first unit step has zero axis-zero
coordinate and nonzero axis-one coordinate. -/
def verticalChoices (b : Bool) : ℕ → Choice := fun _ => (1, b)

/-- The first vertical step is a genuine raw-walk step which is invisible only
in the axis-zero coordinate. -/
theorem verticalChoices_firstStep (b : Bool) :
    latticeCoordinate 0 (spatialJump (verticalChoices b 0)) = 0 ∧
      latticeCoordinate 1 (spatialJump (verticalChoices b 0)) =
        if b then 1 else -1 := by
  cases b <;>
    norm_num [verticalChoices, spatialJump, latticeCoordinate, InfiniteVolume.step]

/-- The vertical-south move used for the whole-fibre clock collision has
native outgoing mass one half at every diagonal-environment vertex. -/
theorem diagonal_verticalSouth_choicePMF (x : Lattice) :
    choicePMF exitVisibilityDiagonalEnvironment x (verticalChoices false 0) = 1 / 2 := by
  rw [choicePMF_apply]
  norm_num [verticalChoices, currentRate, currentForwardRate, currentBackwardRate,
    spatialJump, exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
    SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem goodConstantGap {r : ℝ} (hr : 0 < r) :
    GoodRateTwoGaps (fun _ : ℕ => r) where
  positive _ := hr
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
    have hnr : t < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    refine ⟨n, ?_⟩
    simp only [arrivalTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

private lemma constantGap_mem_goodRealTimeStratum_one
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrr : 1 < r + r) (C : ℕ → Choice) :
    ((fun _ : ℕ => r), C) ∈ goodRealTimeStratum 1 1 := by
  refine ⟨?_, goodConstantGap hr⟩
  have h : r ≤ (1 : ℝ) ∧ 1 < r + r := ⟨hr1, hrr⟩
  simpa [DeterministicTime.quenchedStraddle, SquareIce.PoissonRestart.straddleEvent,
    SquareIce.PoissonRestart.arrival, DeterministicTime.quenchedGap,
    Finset.sum_range_succ] using h

/-- Every vertical choice trajectory collapses to the same nonconstant
axis-zero corrected past on the unit-time one-arrival good stratum.  The whole
clock family on that stratum is invisible, not merely two selected clocks. -/
theorem correctedPastPath_vertical_of_mem_goodRealTimeStratum_one
    (start : Lattice) (b : Bool) (g : RateTwoClockSpace)
    (hz : (g, verticalChoices b) ∈ goodRealTimeStratum 1 1) :
    correctedPastPath 0 diagonalArrowObservable exitVisibilityDiagonalEnvironment start 1
        (g, verticalChoices b) =
      fun t => -(t.1 : ℂ) := by
  have hg : GoodRateTwoGaps g := hz.2
  funext t
  change continuousCorrectedProcess (realizedJumpClock g) 0 diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start (verticalChoices b) (t.1 : ℝ) = _
  rw [continuousCorrectedProcess_diagonalArrowObservable]
  rw [realizedJumpClock_of_good g hg]
  have hs : (goodJumpClock g hg).count (1 : ℝ) = 1 :=
    DeterministicTime.goodJumpClock_count_eq_of_quenchedStraddle
      (g, verticalChoices b) hg hz.1
  have ht : (goodJumpClock g hg).count (t.1 : ℝ) ≤ 1 := by
    rw [← hs]
    exact (goodJumpClock g hg).monotone_count t.2
  have hn : (goodJumpClock g hg).count (t.1 : ℝ) = 0 ∨
      (goodJumpClock g hg).count (t.1 : ℝ) = 1 := by omega
  rcases hn with hn | hn <;> rw [hn] <;>
    cases b <;>
      norm_num [verticalChoices, displacement_succ, displacement_zero,
        spatialJump, latticeCoordinate, exitVisibilityDiagonalDrift,
        InfiniteVolume.step]

private lemma twoThirds_mem_one :
    ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices true) ∈
      goodRealTimeStratum 1 1 := by
  apply constantGap_mem_goodRealTimeStratum_one <;> norm_num

private lemma threeQuarters_mem_one :
    ((fun _ : ℕ => (3 / 4 : ℝ)), verticalChoices true) ∈
      goodRealTimeStratum 1 1 := by
  apply constantGap_mem_goodRealTimeStratum_one <;> norm_num

private lemma twoThirds_down_mem_one :
    ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false) ∈
      goodRealTimeStratum 1 1 := by
  apply constantGap_mem_goodRealTimeStratum_one <;> norm_num

private lemma threeQuarters_down_mem_one :
    ((fun _ : ℕ => (3 / 4 : ℝ)), verticalChoices false) ∈
      goodRealTimeStratum 1 1 := by
  apply constantGap_mem_goodRealTimeStratum_one <;> norm_num

private lemma firstGap_realTimePast_ne :
    realTimePast 0 ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false) ≠
      realTimePast 0 ((fun _ : ℕ => (3 / 4 : ℝ)), verticalChoices false) := by
  intro h
  have hgap := congrArg (fun p => p.1 ⟨0, by simp⟩) h
  norm_num [realTimePast, SquareIce.PoissonRestart.gapPrefix,
    DeterministicTime.quenchedGap] at hgap

private lemma firstChoice_realTimePast_ne :
    realTimePast 0 ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices true) ≠
      realTimePast 0 ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false) := by
  intro h
  have hchoice := congrArg (fun p => p.2 ⟨0, by simp⟩) h
  norm_num [realTimePast, verticalChoices, frestrictLe_apply] at hchoice

/-- The literal reconstruction interface has no instance on the native
nonconstant diagonal-arrow client: two good paths with first gaps `2/3` and
`3/4` have the same corrected past but different strict clock prefixes. -/
theorem no_prefixReconstruction_diagonalArrow_lostFirstGap (start : Lattice) :
    CorrectedNaturalPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 → False := by
  apply not_correctedNaturalPrefixReconstruction_of_collision
    (a := 0)
    (z := ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false))
    (w := ((fun _ : ℕ => (3 / 4 : ℝ)), verticalChoices false))
    twoThirds_down_mem_one threeQuarters_down_mem_one
  · rw [correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start false _
        twoThirds_down_mem_one,
      correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start false _
        threeQuarters_down_mem_one]
  · exact firstGap_realTimePast_ne

/-- In particular, the all-time reconstruction premise consumed by the
normalized occupation/grid results cannot be supplied for this nonconstant
native observable and deterministic environment. -/
theorem no_allTime_prefixReconstruction_diagonalArrow (start : Lattice) :
    (∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start s) → False := by
  intro R
  exact no_prefixReconstruction_diagonalArrow_lostFirstGap start (R 1)

/-- A second, independent collision changes only the first vertical choice,
not the clock.  The lost strict-prefix information is not merely the count or
the holding-time prefix. -/
theorem no_prefixReconstruction_diagonalArrow_lostFirstChoice (start : Lattice) :
    CorrectedNaturalPrefixReconstruction 0 diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start 1 → False := by
  apply not_correctedNaturalPrefixReconstruction_of_collision
    (a := 0)
    (z := ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices true))
    (w := ((fun _ : ℕ => (2 / 3 : ℝ)), verticalChoices false))
    twoThirds_mem_one twoThirds_down_mem_one
  · rw [correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start true _
        twoThirds_mem_one,
      correctedPastPath_vertical_of_mem_goodRealTimeStratum_one start false _
        twoThirds_down_mem_one]
  · exact firstChoice_realTimePast_ne

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
