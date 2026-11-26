/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.FiniteDLRDoubleDefect

/-!
# Native physical-component and coherent-observable client

This file identifies the four-state law with the varying native
`physicalComponents` signs, not with independently sampled external signs.
It also supplies a nonconstant bounded selected-field-coherent coefficient
and computes its actual and resampled integrals on the exact conditioned
four-torus fibre.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FiniteDoubleDefect

open InfiniteVolume FiniteOrbitExample
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open ComponentBandBridge.CompatibleO1
open ComponentBandBridge.CompatibleO1.CoherentE3

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

/-- Boolean indexing of the two native marked components. -/
def doubleSeeds : Bool → Lattice := fun i => if i then seedA else seedB

lemma oddFace_doubleSeeds (i : Bool) : OddFace (doubleSeeds i) := by
  cases i <;> simp [doubleSeeds, oddFace_seedA, oddFace_seedB]

/-- The two native `OddFaceIndex` marks, with no singleton replacement. -/
noncomputable def doubleMarkedSeeds : Finset OddFaceIndex :=
  Finset.univ.image (fun i => (⟨doubleSeeds i, oddFace_doubleSeeds i⟩ : OddFaceIndex))

/-- Canonical injection of Boolean coordinates into the native marked cylinder. -/
noncomputable def doubleMarkedIndex (i : Bool) : doubleMarkedSeeds :=
  ⟨⟨doubleSeeds i, oddFace_doubleSeeds i⟩, by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Periodic lift of an arbitrary configuration in the four-point fibre. -/
noncomputable def fibreLift (ω : Fibre) : Environment := periodicLift ω.1.1

lemma normalizedHeight_fibreLift (ω : Fibre) :
    normalizedHeight (fibreLift ω) = (zeroWindingHeight ω.1).1.1 := by
  exact FlatStar.normalizedHeight_periodicLift_eq_zeroWindingHeight 4 ω.1

lemma fibreLift_eq_stateLift (ω : Fibre) :
    fibreLift ω = stateLift (physicalSigns ω.1) := by
  have h := congrArg Subtype.val (fibreEquiv.right_inv ω)
  change stateEnv (physicalSigns ω.1) = ω.1 at h
  unfold fibreLift stateLift
  exact congrArg (fun η : ZeroWindingEnvironment 4 => periodicLift η.1) h.symm

/-- The selected field is constant on the full actual conditioned fibre. -/
theorem selectedField_fibreLift (ω : Fibre) :
    selectedField (fibreLift ω) = selectedField (stateLift baseSigns) := by
  rw [fibreLift_eq_stateLift]
  exact selectedField_stateLift _

/-- The marked components are good (genuinely finite) on every actual state. -/
lemma goodSeeds_stateLift (s : Bool → Bool) :
    GoodSeeds doubleMarkedSeeds (stateLift s) := by
  intro j hj
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hj
  change (complementComponent (normalizedHeight (stateLift s)) (doubleSeeds i)).Finite
  rw [normalizedHeight_stateLift]
  cases i
  · exact finite_component_state_B s
  · exact finite_component_state_A s

/-- Hence they are good on every configuration of the conditioned fibre. -/
lemma goodSeeds_fibreLift (ω : Fibre) :
    GoodSeeds doubleMarkedSeeds (fibreLift ω) := by
  rw [fibreLift_eq_stateLift]
  exact goodSeeds_stateLift _

/-- The actual native component sign agrees with the sign coordinate carried
by the finite flip action. This theorem uses `physicalComponents`, not merely
the two odd spins in isolation. -/
theorem actualComponentSigns_fibreLift (ω : Fibre) (i : Bool) :
    actualComponentSigns (goodSeeds_fibreLift ω)
      (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i)) =
        physicalSigns ω.1 i := by
  rw [PinnedE3.actualComponentSigns_componentIndex_bool]
  change HeightEnsemble.spinBool
    (oddSpin (normalizedHeight (fibreLift ω)) (doubleSeeds i)) = physicalSigns ω.1 i
  rw [normalizedHeight_fibreLift]
  cases i <;> rfl

/-- The sign-only coefficient is selected-field coherent under the canonical
`transportSigns` map between equal varying physical-component families. -/
theorem selectedFieldCoherent_doubleMarkedSignPullback
    (G : (Bool → Bool) → ℝ) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds doubleMarkedSeeds ω)
      (ε : physicalComponents doubleMarkedSeeds h → Bool) =>
      G (fun i => ε (componentIndex h (doubleMarkedIndex i)))) := by
  intro ω η hω hη hgeom ε
  apply congrArg G
  funext i
  exact (transportSigns_componentIndex hgeom hω hη ε (doubleMarkedIndex i)).symm

/-- A nonconstant sign observable designed to have a nonzero odd moment as
well as a nontrivial product term. -/
def doubleTestObservable (ε : Bool → Bool) : ℝ :=
  ComponentSigns.spin (ε true) * ComponentSigns.spin (ε false) +
    3 * ComponentSigns.spin (ε true) + 5

lemma doubleTestObservable_values :
    doubleTestObservable (fun _ => false) = 3 ∧
      doubleTestObservable (fun b => !b) = 1 ∧
      doubleTestObservable (fun b => b) = 7 ∧
      doubleTestObservable (fun _ => true) = 9 := by
  norm_num [doubleTestObservable, ComponentSigns.spin]

/-- A concrete bounded member of the repaired selected-sign observable class.
The bound nine is checked against all four physical sign vectors. -/
noncomputable def doubleSelectedSignObservable :
    SelectedSignObservable doubleMarkedSeeds 9 where
  apply h ε := doubleTestObservable
    (fun i => ε (componentIndex h (doubleMarkedIndex i)))
  bounded h ε := by
    cases ha : ε (componentIndex h (doubleMarkedIndex true)) <;>
      cases hb : ε (componentIndex h (doubleMarkedIndex false)) <;>
      norm_num [doubleTestObservable, ComponentSigns.spin, ha, hb, abs_of_nonneg]
  coherent := selectedFieldCoherent_doubleMarkedSignPullback doubleTestObservable

lemma expect_doubleTestObservable :
    (𝔼 ε : Bool → Bool, doubleTestObservable ε) = 5 := by
  rw [show (fun ε : Bool → Bool => doubleTestObservable ε) =
      (fun ε => ComponentSigns.spin (ε true) * ComponentSigns.spin (ε false) +
        3 * ComponentSigns.spin (ε true) + 5) from rfl]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ComponentSigns.expect_spin_pair, ← Finset.mul_expect,
    ComponentSigns.expect_spin_eval]
  norm_num

/-- Nontrivial client: the native actual signs are integrable, the resampled
constant is integrable, and the exact actual integral is five. -/
theorem double_native_integral_eq_five :
    Integrable
      (fun ω : Fibre => doubleTestObservable (fun i => actualComponentSigns
        (goodSeeds_fibreLift ω)
        (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i)))) fibreLaw ∧
    Integrable (fun _ : Fibre => (5 : ℝ)) fibreLaw ∧
    (∫ ω : Fibre, doubleTestObservable (fun i => actualComponentSigns
        (goodSeeds_fibreLift ω)
        (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i))) ∂fibreLaw) = 5 := by
  have hid : (fun ω : Fibre => doubleTestObservable (fun i => actualComponentSigns
      (goodSeeds_fibreLift ω)
      (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i)))) =
      (fun ω => doubleTestObservable (physicalSigns ω.1)) := by
    funext ω
    apply congrArg doubleTestObservable
    funext i
    exact actualComponentSigns_fibreLift ω i
  refine ⟨?_, Integrable.of_finite, ?_⟩
  · rw [hid]
    exact Integrable.of_finite
  rw [hid]
  have h := integral_signObservable_of_flip_coherent
    (fun (_ : Fibre) (ε : Bool → Bool) => doubleTestObservable ε) (by
      intro i ω ε
      rfl)
  rw [expect_doubleTestObservable] at h
  rw [h, integral_const]
  simp

/-- Joint native-component normalization, stated directly with the varying
`physicalComponents` and `actualComponentSigns` objects. -/
theorem double_native_sign_probability (σ : Bool → Bool) :
    fibreLaw.real {ω : Fibre | (fun i => actualComponentSigns
      (goodSeeds_fibreLift ω)
      (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i))) = σ} =
      (1 / 4 : ℝ) := by
  have hset : {ω : Fibre | (fun i => actualComponentSigns
      (goodSeeds_fibreLift ω)
      (componentIndex (goodSeeds_fibreLift ω) (doubleMarkedIndex i))) = σ} =
      {ω : Fibre | physicalSigns ω.1 = σ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      funext i
      rw [← actualComponentSigns_fibreLift ω i]
      exact congrFun h i
    · intro h
      funext i
      rw [actualComponentSigns_fibreLift ω i, h]
  rw [hset]
  exact fibreLaw_sign_probability σ

end
end SquareIce.TorusLimit.FiniteDoubleDefect
