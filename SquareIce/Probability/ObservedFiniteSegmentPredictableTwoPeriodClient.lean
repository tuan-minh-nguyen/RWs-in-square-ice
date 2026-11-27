/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentPredictableTwoPeriod
import SquareIce.Probability.ObservedFiniteSegmentCappedLagClient
import SquareIce.Probability.RawFiniteExitBeyondUnit

set_option pp.fullNames true
set_option maxHeartbeats 800000

/-!
# Native diagonal client of the predictable two-period bracket

The first and second coefficients are the east-current indicator and that
indicator multiplied by a clamp of the first residual gap. They use only the
initial current state and the completed first prefix. The ambient spatial law
is still the original history-conditioned partial trajectory.

After normalization by the square root of two, the terminal bracket on an east
current prefix is `(1 + clamp(g₀)²)/8`. At residual `1/2` its value is `5/32`.
The normalized capped/unfinished mixed coefficient at `log 2` is also evaluated
and is strictly positive. No spatial independence or asymptotic FCLT is used.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod.Client

noncomputable section

open Classical
open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag.Client
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.PoissonRestart

/-- The current state is the first step east of the declared start. -/
def eastCurrentEvent (start : Lattice) : Set Lattice :=
  {x | x - start = spatialJump eastChoice}

/-- Bounded initial observable on the actual current lattice state. -/
def eastCurrentObservable (start : Lattice) (x : Lattice) : ℝ :=
  (eastCurrentEvent start).indicator (fun _ => (1 : ℝ)) x

lemma eastCurrentObservable_apply (start : Lattice) (x : Lattice) :
    eastCurrentObservable start x = if x ∈ eastCurrentEvent start then 1 else 0 := by
  classical
  by_cases hx : x ∈ eastCurrentEvent start <;> simp [eastCurrentObservable, Set.indicator, hx]

lemma eastCurrentObservable_sq (start : Lattice) (x : Lattice) :
    (eastCurrentObservable start x) ^ 2 = eastCurrentObservable start x := by
  rw [eastCurrentObservable_apply]
  split_ifs <;> norm_num

lemma eastCurrentObservable_bound (start : Lattice) (x : Lattice) :
    ‖eastCurrentObservable start x‖ ≤ 1 := by
  rw [eastCurrentObservable_apply]
  split_ifs <;> norm_num

lemma measurable_eastCurrentObservable (start : Lattice) :
    Measurable (eastCurrentObservable start) := measurable_of_countable _

/-- First coefficient: the initial east-current indicator. -/
def initialCoefficient (start : Lattice) : Lattice → ℝ := eastCurrentObservable start

lemma initialCoefficient_bound (start : Lattice) (x : Lattice) :
    ‖initialCoefficient start x‖ ≤ 1 := eastCurrentObservable_bound start x

/-- Bounded clamp of a residual clock coordinate to `[0,1]`. -/
def clampResidual (r : ℝ) : ℝ := max (min r 1) 0

lemma measurable_clampResidual : Measurable clampResidual :=
  (measurable_id.min measurable_const).max measurable_const

lemma clampResidual_nonneg' (r : ℝ) : 0 ≤ clampResidual r := by
  exact le_max_right _ _

lemma clampResidual_le_one (r : ℝ) : clampResidual r ≤ 1 := by
  exact max_le (min_le_right _ _) zero_le_one

lemma clampResidual_zero : clampResidual 0 = 0 := by norm_num [clampResidual]
lemma clampResidual_half : clampResidual (1 / 2 : ℝ) = 1 / 2 := by norm_num [clampResidual]

/-- Predictable second coefficient: a clamp of the first residual times the
current east indicator. It cannot inspect the next square-ice choice. -/
def predictableCoefficient (start : Lattice) (p : ℝ × Lattice) : ℝ :=
  clampResidual p.1 * eastCurrentObservable start p.2

lemma measurable_predictableCoefficient (start : Lattice) :
    Measurable (predictableCoefficient start) := by
  exact (measurable_clampResidual.comp measurable_fst).mul
    ((measurable_eastCurrentObservable start).comp measurable_snd)

lemma predictableCoefficient_bound (start : Lattice) (p : ℝ × Lattice) :
    ‖predictableCoefficient start p‖ ≤ 1 := by
  unfold predictableCoefficient
  rw [norm_mul, Real.norm_of_nonneg (clampResidual_nonneg' p.1)]
  calc
    clampResidual p.1 * ‖eastCurrentObservable start p.2‖ ≤ 1 * 1 :=
      mul_le_mul (clampResidual_le_one p.1) (eastCurrentObservable_bound start p.2)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Normalization by the square root of the number of residual periods. -/
def twoPeriodScale : ℝ := (Real.sqrt 2)⁻¹

lemma twoPeriodScale_sq : twoPeriodScale ^ 2 = 1 / 2 := by
  unfold twoPeriodScale
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma spatialJump_injective_twoPeriod : Function.Injective (spatialJump : Choice → Lattice) := by
  intro c d h
  fin_cases c <;> fin_cases d <;>
    first
      | ((norm_num [spatialJump, InfiniteVolume.step] at h); done)
      | rfl

/-- Offset zero on the two-period real-time projection is the literal current
state after choice zero. -/
theorem initialPast_observedRealTimeFuture_zero (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    initialPast (observedRealTimeFuture s start 0 1 z) = walkState start z.2 1 := by
  exact observedWalkSegment_zero start 0 1 z.2

private lemma walkState_one_sub_start (start : Lattice) (C : ℕ → Choice) :
    walkState start C 1 - start = spatialJump (C 0) := by
  change walkState start C (0 + 1) - start = _
  rw [walkState_succ]
  simp

private lemma realTimePast_zero_choice (z : RateTwoClockSpace × (ℕ → Choice)) :
    (realTimePast 0 z).2 segmentZero = z.2 0 := by
  simp [realTimePast, segmentZero, frestrictLe_apply]

/-- The east-current observable on the actual real-time future is determined by
the proper choice prefix, not by a fresh spatial law. -/
theorem eastCurrentObservable_initialPast_realTimeFuture (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    eastCurrentObservable start (initialPast (observedRealTimeFuture s start 0 1 z)) =
      if (realTimePast 0 z).2 segmentZero = eastChoice then 1 else 0 := by
  rw [eastCurrentObservable_apply]
  have hd : initialPast (observedRealTimeFuture s start 0 1 z) - start =
      spatialJump ((realTimePast 0 z).2 segmentZero) := by
    rw [initialPast_observedRealTimeFuture_zero, realTimePast_zero_choice]
    exact walkState_one_sub_start start z.2
  simp only [eastCurrentEvent, Set.mem_ofPred_eq, hd, spatialJump_injective_twoPeriod.eq_iff]

/-- The same evaluation in the definitionally unfolded current-state form. -/
theorem eastCurrentObservable_currentLattice_realTimeFuture (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    eastCurrentObservable start (currentLattice (observedRealTimeFuture s start 0 1 z).2) =
      if (realTimePast 0 z).2 segmentZero = eastChoice then 1 else 0 := by
  exact eastCurrentObservable_initialPast_realTimeFuture s start z

/-- **Pointwise normalized real-time bracket on an east current prefix.**
Residual coordinate zero is the only clock value entering the second
coefficient; residual coordinate one has not yet been used predictively. -/
theorem diagonal_normalizedTerminalBracket_realTimeFuture (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he : (realTimePast 0 z).2 segmentZero = eastChoice) :
    normalizedTwoPeriodBracket twoPeriodScale (initialCoefficient start)
      (predictableCoefficient start) 2 (observedRealTimeFuture s start 0 1 z) =
    (1 / 8 : ℝ) * (1 + (clampResidual
      ((observedRealTimeFuture s start 0 1 z).1 earlierClock)) ^ 2) := by
  change twoPeriodScale ^ 2 *
    (firstFullBracket (initialCoefficient start) (observedRealTimeFuture s start 0 1 z) +
      secondFullBracket (predictableCoefficient start)
        (observedRealTimeFuture s start 0 1 z)) = _
  dsimp [firstFullBracket, secondFullBracket, initialCoefficient,
    predictableCoefficient, firstPast]
  rw [eastCurrentObservable_initialPast_realTimeFuture,
    eastCurrentObservable_currentLattice_realTimeFuture, if_pos he, twoPeriodScale_sq]
  ring

/-- Numerical normalization at zero first residual. -/
theorem diagonal_normalizedTerminalBracket_realTimeFuture_zero (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he : (realTimePast 0 z).2 segmentZero = eastChoice)
    (hr : (observedRealTimeFuture s start 0 1 z).1 earlierClock = 0) :
    normalizedTwoPeriodBracket twoPeriodScale (initialCoefficient start)
      (predictableCoefficient start) 2 (observedRealTimeFuture s start 0 1 z) = 1 / 8 := by
  rw [diagonal_normalizedTerminalBracket_realTimeFuture s start z he, hr, clampResidual_zero]
  norm_num

/-- Numerical normalization at first residual `1/2`. -/
theorem diagonal_normalizedTerminalBracket_realTimeFuture_half (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he : (realTimePast 0 z).2 segmentZero = eastChoice)
    (hr : (observedRealTimeFuture s start 0 1 z).1 earlierClock = 1 / 2) :
    normalizedTwoPeriodBracket twoPeriodScale (initialCoefficient start)
      (predictableCoefficient start) 2 (observedRealTimeFuture s start 0 1 z) = 5 / 32 := by
  rw [diagonal_normalizedTerminalBracket_realTimeFuture s start z he, hr, clampResidual_half]
  norm_num

/-- The two displayed residual values give a strict bracket progression. -/
theorem diagonal_normalizedTerminalBracket_zero_lt_half : (1 / 8 : ℝ) < 5 / 32 := by norm_num

/-- Exact normalized mixed coefficient at residual `1/2` and lag `log 2`.
It is the mixed part of the second-period compensated square, not an asserted
orthogonality relation. -/
theorem diagonal_normalized_second_crossCoefficient_half_logTwo (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he : (realTimePast 0 z).2 segmentZero = eastChoice)
    (hr : (observedRealTimeFuture s start 0 1 z).1 earlierClock = 1 / 2) :
    twoPeriodScale ^ 2 * cappedUnfinishedCrossBracket (Real.log 2) *
      (predictableCoefficient start (firstPast (observedRealTimeFuture s start 0 1 z))) ^ 2 =
    Real.log 2 / 64 - 3 / 512 := by
  dsimp [predictableCoefficient, firstPast]
  rw [hr, clampResidual_half, eastCurrentObservable_currentLattice_realTimeFuture, if_pos he,
    twoPeriodScale_sq, cappedUnfinishedCrossBracket_log_two]
  ring

/-- The normalized mixed coefficient is strictly nonzero at the same data. -/
theorem diagonal_normalized_second_crossCoefficient_half_logTwo_pos (s : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (he : (realTimePast 0 z).2 segmentZero = eastChoice)
    (hr : (observedRealTimeFuture s start 0 1 z).1 earlierClock = 1 / 2) :
    0 < twoPeriodScale ^ 2 * cappedUnfinishedCrossBracket (Real.log 2) *
      (predictableCoefficient start (firstPast (observedRealTimeFuture s start 0 1 z))) ^ 2 := by
  rw [diagonal_normalized_second_crossCoefficient_half_logTwo s start z he hr]
  have hlog := Real.log_two_gt_d9
  linarith

/-- Native actual-kernel martingale for the nontrivial predictable coefficients. -/
theorem diagonal_martingale_normalizedTwoPeriodProcess (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    Martingale (normalizedTwoPeriodProcess twoPeriodScale (initialCoefficient start)
      (predictableCoefficient start)) observedTwoPeriodFiltration
      (observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p) := by
  exact martingale_normalizedTwoPeriodProcess_observedFiniteKernel
    exitVisibilityDiagonalEnvironment start 0 p twoPeriodScale (initialCoefficient start)
    (predictableCoefficient start) (measurable_predictableCoefficient start) 1 1
    (initialCoefficient_bound start) (predictableCoefficient_bound start)

/-- Native actual-kernel compensated square with its full path-dependent
bracket, including all second-period mixed terms. -/
theorem diagonal_martingale_normalizedTwoPeriodCompensatedSquare (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    Martingale (normalizedTwoPeriodCompensatedSquare twoPeriodScale (initialCoefficient start)
      (predictableCoefficient start)) observedTwoPeriodFiltration
      (observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p) := by
  exact martingale_normalizedTwoPeriodCompensatedSquare_observedFiniteKernel
    exitVisibilityDiagonalEnvironment start 0 p twoPeriodScale (initialCoefficient start)
    (predictableCoefficient start) (measurable_predictableCoefficient start) 1 1
    (initialCoefficient_bound start) (predictableCoefficient_bound start)

#check @spatialJump_injective_twoPeriod
#print axioms spatialJump_injective_twoPeriod
#check @walkState_one_sub_start
#print axioms walkState_one_sub_start
#check @realTimePast_zero_choice
#print axioms realTimePast_zero_choice

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableTwoPeriod.Client
