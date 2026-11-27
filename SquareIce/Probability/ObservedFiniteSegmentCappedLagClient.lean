/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentCappedLag
import SquareIce.Probability.RawFiniteExitBeyondUnit
import Mathlib.Analysis.Complex.ExponentialBounds

set_option pp.fullNames true
set_option maxHeartbeats 400000

/-!
# A nonzero normalized current-state client of the capped-lag bracket

On the native diagonal environment, observe whether the current displacement
is east.  At further lag `log 2`, an east prefix gives normalized capped
bracket `(15 - 16 * log 2) / (64 * log 2)`, strictly positive; a south prefix
gives zero.  The unfinished mixed term is also evaluated and is strictly
positive.  Thus the exact capped/unfinished split cannot drop its cross term.

All conditioning remains relative to the actual proper past.  No stationarity,
post-jump prediction, optional stopping, or asymptotic QIP assertion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag.Client

noncomputable section

open Classical
open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.PoissonRestart

/-- Current displacement is the actual outgoing-east spatial jump. -/
def currentEastEvent (start : Lattice) : Set (ObservedWalkSegment 0) :=
  {w | w segmentZero - start = spatialJump eastChoice}

/-- A spatially nonconstant observable of the current, not next, state. -/
def currentEastObservable (start : Lattice) (w : ObservedWalkSegment 0) : ℝ :=
  (currentEastEvent start).indicator (fun _ => (1 : ℝ)) w

lemma currentEastObservable_apply (start : Lattice) (w : ObservedWalkSegment 0) :
    currentEastObservable start w = if w ∈ currentEastEvent start then 1 else 0 := by
  classical
  by_cases hw : w ∈ currentEastEvent start <;>
    simp [currentEastObservable, Set.indicator, hw]

lemma currentEastObservable_sq (start : Lattice) (w : ObservedWalkSegment 0) :
    (currentEastObservable start w) ^ 2 = currentEastObservable start w := by
  rw [currentEastObservable_apply]
  split_ifs <;> norm_num

lemma currentEastObservable_bound (start : Lattice) (w : ObservedWalkSegment 0) :
    ‖currentEastObservable start w‖ ≤ 1 := by
  rw [currentEastObservable_apply]
  split_ifs <;> norm_num

/-- A concrete proper past with positive clock prefix and prescribed initial
outgoing choice. -/
def concretePrefix (c : Choice) :
    (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice) :=
  (fun _ => 1, fun _ => c)

private lemma spatialJump_injective_client : Function.Injective (spatialJump : Choice → Lattice) := by
  intro c d h
  fin_cases c <;> fin_cases d <;>
    first
      | ((norm_num [spatialJump, InfiniteVolume.step] at h); done)
      | rfl

private lemma current_observedPrefix_sub_start (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    observedWalkSegmentOfPrefix start 0 0 p.2 segmentZero - start =
      spatialJump (p.2 segmentZero) := by
  change walkState start (prefixChoices p.2) (0 + 1) - start = _
  rw [walkState_succ]
  simp [prefixChoices, segmentZero]

lemma currentEastObservable_observedPrefix (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    currentEastObservable start (observedWalkSegmentOfPrefix start 0 0 p.2) =
      if p.2 segmentZero = eastChoice then 1 else 0 := by
  rw [currentEastObservable_apply]
  simp only [currentEastEvent, Set.mem_ofPred_eq, current_observedPrefix_sub_start,
    spatialJump_injective_client.eq_iff]

/-- At horizon zero extension `a+0`, the original partial-trajectory factor is
literally the current-prefix Dirac law, not a fresh skeleton law. -/
lemma currentPrefixSpatialMeasure_eq_dirac (ω : Environment) (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start)
      0 (0 + 0) p.2).map (observedWalkSegmentOfPrefix start 0 0) =
      Measure.dirac (observedWalkSegmentOfPrefix start 0 0 p.2) := by
  simp only [Nat.add_zero, Kernel.partialTraj_self]
  rw [Kernel.id_apply, Measure.map_dirac]

/-- Natural finite-horizon normalization of the current spatial observable. -/
def normalizedCurrentObservable (start : Lattice) (w : ObservedWalkSegment 0) : ℝ :=
  (Real.sqrt (Real.log 2))⁻¹ * currentEastObservable start w

lemma normalizedCurrentObservable_bound (start : Lattice) :
    let c := (Real.sqrt (Real.log 2))⁻¹
    ∀ w, ‖normalizedCurrentObservable start w‖ ≤ c := by
  intro c w
  change ‖c * currentEastObservable start w‖ ≤ c
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  calc
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (currentEastObservable_bound start w) hc
    _ = c := mul_one c

lemma normalizedCurrentObservable_sq (start : Lattice) (w : ObservedWalkSegment 0) :
    (normalizedCurrentObservable start w) ^ 2 =
      (Real.log 2)⁻¹ * currentEastObservable start w := by
  unfold normalizedCurrentObservable
  rw [mul_pow, currentEastObservable_sq, inv_pow, Real.sq_sqrt (Real.log_pos (by norm_num)).le]

/-- Exact tail mass at the evaluated horizon. -/
lemma exp_neg_two_log_two : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
  rw [show -(2 * Real.log 2) = -(((2 : ℕ) : ℝ) * Real.log 2) by norm_num,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma cappedHoldingMean_log_two : cappedHoldingMean (Real.log 2) = 3 / 8 := by
  unfold cappedHoldingMean
  rw [exp_neg_two_log_two]
  norm_num

lemma cappedHoldingBracket_log_two :
    cappedHoldingBracket (Real.log 2) = 15 / 64 - Real.log 2 / 4 := by
  unfold cappedHoldingBracket
  rw [exp_neg_two_log_two]
  ring

lemma unfinishedLagBracket_log_two : unfinishedLagBracket (Real.log 2) = 7 / 64 := by
  unfold unfinishedLagBracket
  rw [exp_neg_two_log_two]
  norm_num

lemma cappedUnfinishedCrossBracket_log_two :
    cappedUnfinishedCrossBracket (Real.log 2) =
      Real.log 2 / 8 - 3 / 64 := by
  unfold cappedUnfinishedCrossBracket
  rw [exp_neg_two_log_two, cappedHoldingMean_log_two]
  ring

/-- The genuinely nonzero cross term which would be lost by an orthogonality
assumption. -/
theorem cappedUnfinishedCrossBracket_log_two_pos :
    0 < cappedUnfinishedCrossBracket (Real.log 2) := by
  rw [cappedUnfinishedCrossBracket_log_two]
  have hi := Real.log_two_gt_d9
  linarith

/-- Normalized bracket evaluated on an east current prefix. -/
def normalizedLogTwoBracket : ℝ :=
  cappedHoldingBracket (Real.log 2) / Real.log 2

lemma normalizedLogTwoBracket_eq :
    normalizedLogTwoBracket = (15 - 16 * Real.log 2) / (64 * Real.log 2) := by
  unfold normalizedLogTwoBracket
  rw [cappedHoldingBracket_log_two]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

lemma normalizedLogTwoBracket_pos : 0 < normalizedLogTwoBracket := by
  rw [normalizedLogTwoBracket_eq]
  have hi := Real.log_two_lt_d9
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_pos
  · nlinarith
  · positivity

/-- Exact normalized current bracket on any concrete past. -/
theorem diagonal_normalized_current_bracket (start : Lattice) (c : Choice) :
    (∫ z, (observedCappedCurrentInnovation (Real.log 2)
      (normalizedCurrentObservable start) z) ^ 2
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 0
        (concretePrefix c)) =
      normalizedLogTwoBracket *
        (if c = eastChoice then 1 else 0) := by
  rw [integral_observedCappedCurrentInnovation_sq _ _ _ _
    (Real.log_pos (by norm_num)).le _ _ (normalizedCurrentObservable_bound start),
    currentPrefixSpatialMeasure_eq_dirac, integral_dirac,
    normalizedCurrentObservable_sq, currentEastObservable_observedPrefix]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold normalizedLogTwoBracket
  by_cases hc : c = eastChoice
  · subst c
    simp only [concretePrefix, segmentZero]
    field_simp
  · simp [concretePrefix, segmentZero, hc]

/-- The east-prefix normalized bracket is exactly nonzero on the actual
history-conditioned clock/choice kernel. -/
theorem diagonal_east_normalized_current_bracket_pos (start : Lattice) :
    0 < ∫ z, (observedCappedCurrentInnovation (Real.log 2)
      (normalizedCurrentObservable start) z) ^ 2
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 0
        (concretePrefix eastChoice) := by
  rw [diagonal_normalized_current_bracket]
  simpa using normalizedLogTwoBracket_pos

/-- Its centred first moment remains zero after normalization. -/
theorem diagonal_normalized_current_firstMoment (start : Lattice) (c : Choice) :
    (∫ z, observedCappedCurrentInnovation (Real.log 2)
      (normalizedCurrentObservable start) z
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 0
        (concretePrefix c)) = 0 := by
  exact integral_observedCappedCurrentInnovation _ _ _ _
    (Real.log_pos (by norm_num)).le _ _ (normalizedCurrentObservable_bound start)

/-- **Actual real-time normalized client.** Given the proper past, the capped
bracket is the displayed positive constant times the current east indicator;
the conditional mean is zero by `condExp_observedCappedCurrentInnovation_succ`. -/
theorem diagonal_normalized_current_condExp_bracket (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (s : ℝ) 1])[
      fun z => (observedCappedCurrentInnovation (Real.log 2)
        (normalizedCurrentObservable start)
        (observedRealTimeFuture (s : ℝ) start 0 0 z)) ^ 2 |
      MeasurableSpace.comap (realTimePast 0) inferInstance] =ᵐ[
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
          quenchedStraddle (s : ℝ) 1]]
      fun z => normalizedLogTwoBracket *
        (if (realTimePast 0 z).2 segmentZero = eastChoice then 1 else 0) := by
  have h := condExp_observedCappedCurrentInnovation_sq_succ
    exitVisibilityDiagonalEnvironment start hs 0 (h := Real.log 2)
      (Real.log_pos (by norm_num)).le (normalizedCurrentObservable start) _
      (normalizedCurrentObservable_bound start)
  filter_upwards [h] with z hz
  rw [hz, currentPrefixSpatialMeasure_eq_dirac, integral_dirac,
    normalizedCurrentObservable_sq, currentEastObservable_observedPrefix]
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  unfold normalizedLogTwoBracket
  by_cases he : (realTimePast 0 z).2 segmentZero = eastChoice
  · simp only [he, if_pos, mul_one]
    field_simp [hlog]
  · simp [he]

/-- Centering is also an AE statement on the same actual real-time experiment
and exactly the same prediction sigma algebra. -/
theorem diagonal_normalized_current_condExp_mean (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (s : ℝ) 1])[
      fun z => observedCappedCurrentInnovation (Real.log 2)
        (normalizedCurrentObservable start)
        (observedRealTimeFuture (s : ℝ) start 0 0 z) |
      MeasurableSpace.comap (realTimePast 0) inferInstance] =ᵐ[
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
          quenchedStraddle (s : ℝ) 1]] 0 := by
  exact condExp_observedCappedCurrentInnovation_succ
    exitVisibilityDiagonalEnvironment start hs 0 (h := Real.log 2)
      (Real.log_pos (by norm_num)).le (normalizedCurrentObservable start) _
      (normalizedCurrentObservable_bound start)

-- Private-helper axiom reports in the defining scope.
#check @spatialJump_injective_client
#print axioms spatialJump_injective_client
#check @current_observedPrefix_sub_start
#print axioms current_observedPrefix_sub_start

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.CappedLag.Client
