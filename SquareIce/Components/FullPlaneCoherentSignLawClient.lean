import SquareIce.Components.FullPlaneCoherentSignLaw
import SquareIce.Components.PhysicalComponentConditionalMomentsClient
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Native clients for the full-plane marked sign law

The concrete calculation uses the previously checked four-point physical
component.  Two distinct odd-face marks share one sign.  Constant targets are
compatible and have fair mass `1/2`; a split target is incompatible and has
fair mass zero.  This is a finite deterministic sign-average client, not a
claim that the orbit law is the intended infinite-volume Gibbs measure.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client

open FullPlaneSignLaw SquareIce.TorusLimit SquareIce.FiniteOrbitExample

noncomputable section

/-- The two marked representatives, as elements of the two-mark cylinder. -/
def seedInMarks : defectTwoMarks :=
  ⟨defectSeedMark, by simp [defectTwoMarks]⟩

/-- The outer representative of the same four-point component. -/
def outerInMarks : defectTwoMarks :=
  ⟨defectOuterMark, by simp [defectTwoMarks]⟩

private lemma outer_mem_component {ω : Environment} (hω : ω ∈ defectCylinder) :
    (3, 0) ∈ complementComponent (normalizedHeight ω) seed := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω]
  simp +decide

/-- Both physical-component indices coincide on the four-point sector. -/
theorem componentIndex_outer_eq_seed {ω : Environment} (hω : ω ∈ defectCylinder) :
    componentIndex (goodSeeds_defectTwoMarks hω) outerInMarks =
      componentIndex (goodSeeds_defectTwoMarks hω) seedInMarks := by
  apply Subtype.ext
  change physicalComponent (goodSeeds_defectTwoMarks hω) outerInMarks =
    physicalComponent (goodSeeds_defectTwoMarks hω) seedInMarks
  exact (physicalComponent_eq_of_complement_eq_of_marks
    (goodSeeds_defectTwoMarks hω) (goodSeeds_defectTwoMarks hω)
    seedInMarks outerInMarks
    (SaturatedActualPhase.complementComponent_eq_of_mem (outer_mem_component hω))).symm

/-- Every component index in the two-mark partition is the common one. -/
theorem componentIndex_eq_seed {ω : Environment} (hω : ω ∈ defectCylinder)
    (i : defectTwoMarks) :
    componentIndex (goodSeeds_defectTwoMarks hω) i =
      componentIndex (goodSeeds_defectTwoMarks hω) seedInMarks := by
  have hi : i = seedInMarks ∨ i = outerInMarks := by
    have hi' : i.1 = defectSeedMark ∨ i.1 = defectOuterMark := by
      simpa only [defectTwoMarks, Finset.mem_insert, Finset.mem_singleton] using i.2
    rcases hi' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases hi with rfl | rfl
  · rfl
  · exact componentIndex_outer_eq_seed hω

/-- There is exactly one physical component in this non-singleton two-mark
example, despite the two distinct odd-face representatives. -/
theorem card_physicalComponents_defectTwoMarks {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    Fintype.card (physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω)) = 1 := by
  let _ : Subsingleton (physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω)) :=
    ⟨fun c d => by
      obtain ⟨i, rfl⟩ := componentIndex_surjective (goodSeeds_defectTwoMarks hω) c
      obtain ⟨j, rfl⟩ := componentIndex_surjective (goodSeeds_defectTwoMarks hω) d
      exact (componentIndex_eq_seed hω i).trans (componentIndex_eq_seed hω j).symm⟩
  exact Fintype.card_eq_one_iff.mpr
    ⟨componentIndex (goodSeeds_defectTwoMarks hω) seedInMarks,
      fun c => Subsingleton.elim _ _⟩

/-- The constant-false target on both marks. -/
def constantFalseTarget : defectTwoMarks → Bool := fun _ => false

/-- The target requesting opposite bits at two marks of one component. -/
def splitTarget : defectTwoMarks → Bool :=
  fun i => if i = seedInMarks then false else true

private lemma outerInMarks_ne_seedInMarks : outerInMarks ≠ seedInMarks := by
  intro h
  have hc := congrArg (fun i : OddFaceIndex => i.1) (congrArg Subtype.val h)
  norm_num [outerInMarks, seedInMarks, defectOuterMark, defectSeedMark, seed] at hc

/-- The split target is mathematically incompatible with the actual duplicate
component, not merely absent from a chosen sample of sign vectors. -/
theorem not_compatible_splitTarget {ω : Environment} (hω : ω ∈ defectCylinder) :
    ¬ MarkSignCompatible (goodSeeds_defectTwoMarks hω) splitTarget := by
  intro hσ
  have h := hσ outerInMarks seedInMarks (componentIndex_outer_eq_seed hω)
  simp [splitTarget, outerInMarks_ne_seedInMarks] at h

/-- **Non-singleton fair-fibre client.**  The common sign of the two marked
representatives has exact conditional mass `1/2`. -/
theorem expect_constantFalseTarget_defect {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    (𝔼 ε : physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω) → Bool,
      (markSignObservable constantFalseTarget).apply
        (goodSeeds_defectTwoMarks hω) ε) = (1 / 2 : ℝ) := by
  rw [expect_markSignObservable]
  have hσ : MarkSignCompatible (goodSeeds_defectTwoMarks hω) constantFalseTarget := by
    intro _ _ _
    rfl
  rw [if_pos hσ, card_physicalComponents_defectTwoMarks hω]
  norm_num

/-- The inconsistent split prescription has exactly zero conditional mass. -/
theorem expect_splitTarget_defect {ω : Environment} (hω : ω ∈ defectCylinder) :
    (𝔼 ε : physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω) → Bool,
      (markSignObservable splitTarget).apply
        (goodSeeds_defectTwoMarks hω) ε) = 0 := by
  rw [expect_markSignObservable, if_neg (not_compatible_splitTarget hω)]

/-- Consumer at the intended E1 model type.  This retains the actual E1 limit,
coherent sign law, crossing law and native radius interface; it proves no one
of those inputs. -/
theorem balancedPlane_marked_sign_law_client (P : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A)
    (S : CoherentConsumer.CoherentE3Input P.model) :
    (∀ᵐ ω ∂P.model.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂P.model.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂P.model.π) :=
  simultaneous_fullPlane_marked_sign_law P.model A hradius S

end

end SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client

#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integral_marked_sign_fiber_nonvacuous
#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.simultaneous_fullPlane_marked_sign_law
#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.expect_constantFalseTarget_defect
#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.expect_splitTarget_defect
#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.balancedPlane_marked_sign_law_client
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.expect_constantFalseTarget_defect
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.expect_splitTarget_defect
#print axioms SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.Client.balancedPlane_marked_sign_law_client
