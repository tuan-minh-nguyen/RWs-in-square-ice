/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentLaw
import SquareIce.Probability.RawFiniteExitBeyondUnit

/-!
# A nonzero diagonal-environment client of the finite observed law

Conditioned on an arbitrary proper prefix through skeleton index zero, the
observed segment has offsets zero and one.  On the native diagonal environment,
its next increment is east with mass `1/2`.  The event below also leaves both
residual gaps unrestricted, so its evaluation uses the full finite clock/walk
product formula rather than only a skeleton marginal.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.RawFiniteExitBeyondUnit
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

/-- The observed one-step increment is east. -/
def nextEastWalkEvent : Set (ObservedWalkSegment 1) :=
  {x | x ⟨1, by simp⟩ - x ⟨0, by simp⟩ = spatialJump eastChoice}

/-- The same path event, with both residual gaps unrestricted. -/
def nextEastFullEvent : Set (ResidualGapSegment 1 × ObservedWalkSegment 1) :=
  Set.univ ×ˢ nextEastWalkEvent

private lemma spatialJump_injective : Function.Injective (spatialJump : Choice → Lattice) := by
  intro c d h
  fin_cases c <;> fin_cases d <;>
    first
    | ((norm_num [spatialJump, InfiniteVolume.step] at h); done)
    | rfl

private lemma observedWalkSegmentOfPrefix_sub (start : Lattice)
    (h : (i : ↥(Finset.Iic (0 + 1))) → Choice) :
    observedWalkSegmentOfPrefix start 0 1 h ⟨1, by simp⟩ -
        observedWalkSegmentOfPrefix start 0 1 h ⟨0, by simp⟩ =
      spatialJump (h ⟨1, by simp⟩) := by
  have hstep : observedWalkSegmentOfPrefix start 0 1 h ⟨1, by simp⟩ =
      observedWalkSegmentOfPrefix start 0 1 h ⟨0, by simp⟩ +
        spatialJump (h ⟨1, by simp⟩) := by
    change walkState start (prefixChoices h) 2 =
      walkState start (prefixChoices h) 1 + spatialJump (h ⟨1, by simp⟩)
    rw [show 2 = 1 + 1 by omega, walkState_succ]
    congr 2
  rw [hstep]
  abel

private lemma nextEast_preimage (start : Lattice) :
    observedWalkSegmentOfPrefix start 0 1 ⁻¹' nextEastWalkEvent =
      (fun h : (i : ↥(Finset.Iic (0 + 1))) → Choice ↦ h ⟨1, by simp⟩) ⁻¹'
        {eastChoice} := by
  ext h
  change observedWalkSegmentOfPrefix start 0 1 h ⟨1, by simp⟩ -
      observedWalkSegmentOfPrefix start 0 1 h ⟨0, by simp⟩ = spatialJump eastChoice ↔
    h ⟨1, by simp⟩ = eastChoice
  rw [observedWalkSegmentOfPrefix_sub]
  exact spatialJump_injective.eq_iff

private lemma partialTraj_observed_nextEast
    (start : Lattice) (p : (i : ↥(Finset.Iic 0)) → Choice) :
    ((Kernel.partialTraj (X := fun _ : ℕ ↦ Choice)
        (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p).map
      (observedWalkSegmentOfPrefix start 0 1)) nextEastWalkEvent = 1 / 2 := by
  rw [Measure.map_apply (measurable_observedWalkSegmentOfPrefix start 0 1)
    MeasurableSet.of_discrete, nextEast_preimage]
  have heval :
      (Kernel.partialTraj (X := fun _ : ℕ ↦ Choice)
        (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p).map
        (fun h : (i : ↥(Finset.Iic (0 + 1))) → Choice ↦ h ⟨1, by simp⟩) =
      nextChoiceKernel exitVisibilityDiagonalEnvironment start 0 p := by
    have h := Kernel.map_partialTraj_succ_self (X := fun _ : ℕ ↦ Choice)
      (κ := nextChoiceKernel exitVisibilityDiagonalEnvironment start) (a := 0)
    have hp := congrArg (fun K : Kernel ((i : ↥(Finset.Iic 0)) → Choice) Choice ↦ K p) h
    rw [Kernel.map_apply _ (by fun_prop)] at hp
    exact hp
  rw [← Measure.map_apply (measurable_pi_apply (⟨1, by simp⟩ : ↥(Finset.Iic (0 + 1))))
    (measurableSet_singleton eastChoice), heval]
  simpa [eastChoice, southChoice] using
    (diagonal_nextChoiceKernel_singleton start p eastChoice)

/-- **Nonzero actual-data client.**  For every proper prefix, the finite
conditional clock/walk law assigns mass `1/2` to an east next observed increment
with both residual gaps unrestricted. -/
theorem diagonal_observedFiniteKernel_nextEast
    (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p
      nextEastFullEvent = 1 / 2 := by
  let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  rw [observedFiniteKernel_apply]
  change ((Measure.pi fun _ : ↥(Finset.Iic 1) ↦ expMeasure (2 : ℝ)).prod
    ((Kernel.partialTraj (X := fun _ : ℕ ↦ Choice)
      (nextChoiceKernel exitVisibilityDiagonalEnvironment start) 0 (0 + 1) p.2).map
        (observedWalkSegmentOfPrefix start 0 1))) (Set.univ ×ˢ nextEastWalkEvent) = _
  rw [Measure.prod_prod, measure_univ, one_mul]
  exact partialTraj_observed_nextEast start p.2

/-- The computed mass is strictly positive. -/
theorem diagonal_observedFiniteKernel_nextEast_pos
    (start : Lattice)
    (p : (↥(Finset.range (0 + 1)) → ℝ) × ((i : ↥(Finset.Iic 0)) → Choice)) :
    0 < observedFiniteKernel exitVisibilityDiagonalEnvironment start 0 1 p
      nextEastFullEvent := by
  rw [diagonal_observedFiniteKernel_nextEast]
  norm_num

/-- East and south are distinct actual outgoing choices in the client. -/
theorem eastChoice_ne_southChoice : eastChoice ≠ southChoice := by
  decide

-- Private-helper signatures and axiom reports, in their defining scope.
#check @spatialJump_injective
#print axioms spatialJump_injective
#check @observedWalkSegmentOfPrefix_sub
#print axioms observedWalkSegmentOfPrefix_sub
#check @nextEast_preimage
#print axioms nextEast_preimage
#check @partialTraj_observed_nextEast
#print axioms partialTraj_observed_nextEast

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.Client
