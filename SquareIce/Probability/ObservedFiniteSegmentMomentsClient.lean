/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentMoments
import SquareIce.Probability.ObservedFiniteSegmentLawClient

set_option pp.fullNames true

/-!
# A nonconstant diagonal client of the observed conditional moments

At skeleton times one and two, use a unit weight and the indicator of an east
observed increment. On the native diagonal environment, the latter has mass one
half. The raw residual-gap weighted sum therefore has mean `3/4`, its centred
version has mean zero, and its exact second moment is `3/8`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments.Client

noncomputable section

open Classical

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.RealTimeFullSkeleton
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Client
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.PoissonRestart

local instance rateTwoExpProbability : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The real indicator of the actual east observed increment. -/
def eastRealObservable : ObservedWalkSegment 1 → ℝ :=
  nextEastWalkEvent.indicator (fun _ => (1 : ℝ))

/-- Unit weight at offset zero and the nonconstant east indicator at offset one. -/
def diagonalTwoStageWeights :
    (i : ↥(Finset.Iic 1)) → ObservedWalkSegment 1 → ℝ :=
  fun i => if i.1 = 0 then (fun _ => 1) else eastRealObservable

lemma eastRealObservable_apply (w : ObservedWalkSegment 1) :
    eastRealObservable w = if w ∈ nextEastWalkEvent then 1 else 0 := by
  classical
  by_cases hw : w ∈ nextEastWalkEvent <;> simp [eastRealObservable, Set.indicator, hw]

lemma eastRealObservable_sq (w : ObservedWalkSegment 1) :
    (eastRealObservable w) ^ 2 = eastRealObservable w := by
  classical
  rw [eastRealObservable_apply]
  split_ifs <;> norm_num

lemma diagonalTwoStageWeights_bound (i : ↥(Finset.Iic 1)) (w : ObservedWalkSegment 1) :
    ‖diagonalTwoStageWeights i w‖ ≤ 1 := by
  classical
  rw [diagonalTwoStageWeights]
  split_ifs
  · simp
  · rw [eastRealObservable_apply]
    split_ifs <;> norm_num

private lemma univ_Iic_one :
    (Finset.univ : Finset ↥(Finset.Iic 1)) =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by
  decide

private lemma zero_ne_one_Iic_one :
    (⟨0, by simp⟩ : ↥(Finset.Iic 1)) ≠ ⟨1, by simp⟩ := by
  intro h
  have := congrArg Subtype.val h
  norm_num at this

lemma sum_diagonalTwoStageWeights (w : ObservedWalkSegment 1) :
    ∑ i, diagonalTwoStageWeights i w = 1 + eastRealObservable w := by
  rw [univ_Iic_one, Finset.sum_pair zero_ne_one_Iic_one]
  simp [diagonalTwoStageWeights]

lemma sum_diagonalTwoStageWeights_sq (w : ObservedWalkSegment 1) :
    ∑ i, (diagonalTwoStageWeights i w) ^ 2 = 1 + eastRealObservable w := by
  rw [univ_Iic_one, Finset.sum_pair zero_ne_one_Iic_one]
  simp [diagonalTwoStageWeights, eastRealObservable_sq]

/-- The spatial walk marginal extracted from the reviewed full clock/walk
client; the two residual gaps are simply integrated out. -/
lemma diagonal_observedWalkMeasure_nextEast (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
        (observedWalkSegmentOfPrefix start 0 1)) nextEastWalkEvent = 1 / 2 := by
  have h := diagonal_observedFiniteKernel_nextEast start p
  rw [observedFiniteKernel_apply] at h
  change ((Measure.pi fun _ : ↥(Finset.Iic 1) => expMeasure (2 : ℝ)).prod
    ((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
        (observedWalkSegmentOfPrefix start 0 1))) (Set.univ ×ˢ nextEastWalkEvent) = 1 / 2 at h
  rw [Measure.prod_prod, measure_univ, one_mul] at h
  exact h

lemma integral_eastRealObservable (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (∫ w, eastRealObservable w
      ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice)
        (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
          (observedWalkSegmentOfPrefix start 0 1))) = 1 / 2 := by
  change (∫ w, nextEastWalkEvent.indicator (1 : ObservedWalkSegment 1 → ℝ) w
    ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
        (observedWalkSegmentOfPrefix start 0 1))) = 1 / 2
  rw [integral_indicator_one MeasurableSet.of_discrete,
    measureReal_def, diagonal_observedWalkMeasure_nextEast]
  norm_num

private lemma integrable_eastRealObservable (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
      (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
        (observedWalkSegmentOfPrefix start 0 1)
    let _ : IsProbabilityMeasure ν :=
      Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start 0 1).aemeasurable
    Integrable eastRealObservable ν := by
  classical
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
      (observedWalkSegmentOfPrefix start 0 1)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start 0 1).aemeasurable
  apply Integrable.of_bound (measurable_of_countable eastRealObservable).aestronglyMeasurable 1
  filter_upwards with w
  rw [eastRealObservable_apply]
  split_ifs <;> norm_num

lemma integral_one_add_eastRealObservable (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (∫ w, 1 + eastRealObservable w
      ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice)
        (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
          (observedWalkSegmentOfPrefix start 0 1))) = 3 / 2 := by
  let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
    (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
      (observedWalkSegmentOfPrefix start 0 1)
  let _ : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_observedWalkSegmentOfPrefix start 0 1).aemeasurable
  rw [integral_add (integrable_const _) (integrable_eastRealObservable start p),
    integral_const, probReal_univ, one_smul, integral_eastRealObservable]
  norm_num

/-- Exact nonzero first moment of the raw two-stage residual-gap weighted sum. -/
theorem diagonal_twoStage_firstMoment (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (∫ z, observedGapWeightedSum diagonalTwoStageWeights z
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p) = 3 / 4 := by
  rw [integral_observedGapWeightedSum _ _ _ _ _ _ 1 diagonalTwoStageWeights_bound]
  simp_rw [sum_diagonalTwoStageWeights]
  rw [integral_one_add_eastRealObservable]
  norm_num

/-- The centred two-stage observation has exactly zero conditional mean. -/
theorem diagonal_twoStage_compensated_firstMoment (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (∫ z, observedCompensatedSum diagonalTwoStageWeights z
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p) = 0 := by
  exact integral_observedCompensatedSum _ _ _ _ _ _ 1 diagonalTwoStageWeights_bound

/-- Exact nonconstant-client second moment `1/4 * (1 + 1/2) = 3/8`. -/
theorem diagonal_twoStage_compensated_secondMoment (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    (∫ z, (observedCompensatedSum diagonalTwoStageWeights z) ^ 2
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p) = 3 / 8 := by
  rw [integral_observedCompensatedSum_sq _ _ _ _ _ _ 1 diagonalTwoStageWeights_bound]
  simp_rw [sum_diagonalTwoStageWeights_sq]
  rw [integral_one_add_eastRealObservable]
  norm_num

theorem diagonal_twoStage_compensated_secondMoment_pos (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    0 < ∫ z, (observedCompensatedSum diagonalTwoStageWeights z) ^ 2
      ∂observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p := by
  rw [diagonal_twoStage_compensated_secondMoment]
  norm_num

/-- Numerical conditional expectation on the actual positive-time clock/choice
experiment, not just on the finite kernel. -/
theorem diagonal_twoStage_condExp_secondMoment (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    ((independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
      quenchedStraddle (s : ℝ) 1])[
      fun z => (observedCompensatedSum diagonalTwoStageWeights
        (observedRealTimeFuture (s : ℝ) start 0 1 z)) ^ 2 |
      MeasurableSpace.comap (realTimePast 0) inferInstance] =ᵐ[
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)[|
          quenchedStraddle (s : ℝ) 1]]
      fun _ => (3 / 8 : ℝ) := by
  have h := condExp_observedCompensatedSum_sq_succ exitVisibilityDiagonalEnvironment
    start hs 0 1 diagonalTwoStageWeights 1 diagonalTwoStageWeights_bound
  filter_upwards [h] with z hz
  rw [hz]
  simp_rw [sum_diagonalTwoStageWeights_sq]
  rw [integral_one_add_eastRealObservable]
  norm_num

lemma eastRealObservable_nonconstant (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    ¬ ∃ c : ℝ, ∀ w, eastRealObservable w = c := by
  classical
  rintro ⟨c, hc⟩
  have hi := integral_eastRealObservable start p
  have heq : (∫ w, eastRealObservable w
      ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice)
        (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
          (observedWalkSegmentOfPrefix start 0 1))) = c := by
    calc
      _ = ∫ _w : ObservedWalkSegment 1, c
          ∂((Kernel.partialTraj (X := fun _ : ℕ => Choice)
            (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
              (observedWalkSegmentOfPrefix start 0 1)) := by
            apply integral_congr_ae
            filter_upwards with w
            exact hc w
      _ = c := by
        let ν := (Kernel.partialTraj (X := fun _ : ℕ => Choice)
          (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
            (observedWalkSegmentOfPrefix start 0 1)
        let _ : IsProbabilityMeasure ν :=
          Measure.isProbabilityMeasure_map
            (measurable_observedWalkSegmentOfPrefix start 0 1).aemeasurable
        rw [integral_const, probReal_univ, one_smul]
  have hcval : c = 1 / 2 := by linarith
  let w₀ : ObservedWalkSegment 1 := fun _ => 0
  have hw := hc w₀
  by_cases he : w₀ ∈ nextEastWalkEvent
  · rw [eastRealObservable_apply, if_pos he] at hw
    linarith
  · rw [eastRealObservable_apply, if_neg he] at hw
    linarith

-- Module-local instance and private-helper signatures/axiom reports in their
-- defining scope.
#check @rateTwoExpProbability
#print axioms rateTwoExpProbability
#check @univ_Iic_one
#print axioms univ_Iic_one
#check @zero_ne_one_Iic_one
#print axioms zero_ne_one_Iic_one
#check @integrable_eastRealObservable
#print axioms integrable_eastRealObservable

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments.Client
