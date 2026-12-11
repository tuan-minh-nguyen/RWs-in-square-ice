import SquareIce.Components.PinnedFlatStarE3
import SquareIce.Components.CoherentComponentSigns
import SquareIce.Components.ActualSignMoments

/-!
# Selected-field-coherent physical-component observables

The old `E3PhysicalComponentSignInput` quantifies over coefficients which may
inspect the odd signs that the conditional kernel resamples. This module
introduces the missing covariance condition. Component signs are transported
along the equality of varying component families determined by the selected
field; a coherent coefficient commutes with that transport.

The construction is only an observable/interface repair. It does not assert
that an arbitrary stationary measure has the conditional fair-sign law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3

open E3Integrity ComponentNormalized

noncomputable section

/-- Sign-modulated coefficients are structurally excluded. If two environments
have identical selected fields but opposite actual signs at a marked
component, the old `modulatedSpinObservable` cannot be selected-field
coherent. The proof evaluates the all-true test vector after canonical
component transport. -/
theorem not_selectedFieldCoherent_modulatedSpinObservable
    {s : Finset OddFaceIndex} (i : s) {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hgeom : selectedField ω = selectedField η)
    (hchange : actualComponentSigns hω (componentIndex hω i) ≠
      actualComponentSigns hη (componentIndex hη i)) :
    ¬ SelectedFieldCoherent (fun {ζ} (h : GoodSeeds s ζ) =>
      PinnedE3.modulatedSpinObservable i h) := by
  intro hc
  have heq := hc hω hη hgeom (fun _ => true)
  unfold PinnedE3.modulatedSpinObservable at heq
  dsimp only at heq
  rw [transportSigns_componentIndex hgeom hω hη (fun _ => true) i] at heq
  cases hleft : actualComponentSigns hω (componentIndex hω i) <;>
    cases hright : actualComponentSigns hη (componentIndex hη i) <;>
    simp [hleft, hright, ComponentSigns.spin] at heq hchange

namespace HeightEnsembleBridge

open SquareIce.HeightEnsemble

variable {ι : Type*} [Fintype ι] {seeds : ι → Lattice}

/-- The actual arrow environment represented by a normalized height. -/
noncomputable def environment (h : NormalizedHeight) : Environment :=
  arrowOfHeight h.1 h.2.2

lemma normalizedHeight_environment (h : NormalizedHeight) :
    normalizedHeight (environment h) = h.1 := by
  symm
  apply normalizedHeight_unique h.2.1
  exact arrowOfHeight_rep _ _

/-- The finite native marked cylinder associated to an ensemble's seeds. -/
noncomputable def markedSeeds (E : HeightEnsemble seeds) : Finset OddFaceIndex :=
  Finset.univ.image (fun i => (⟨seeds i, E.oddSeeds i⟩ : OddFaceIndex))

/-- Canonically mark the seed indexed by `i`, even when different indices
choose the same face (the latter case is detected rather than hidden). -/
noncomputable def markedIndex (E : HeightEnsemble seeds) (i : ι) : markedSeeds E :=
  ⟨⟨seeds i, E.oddSeeds i⟩, by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩⟩

lemma goodSeeds_markedSeeds (E : HeightEnsemble seeds) (h : E.Config) :
    GoodSeeds (markedSeeds E) (environment h.1) := by
  intro j hj
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hj
  change (complementComponent (normalizedHeight (environment h.1)) (seeds i)).Finite
  rw [normalizedHeight_environment]
  exact E.finiteComponents h.1 h.2 i

/-- The flip action's Boolean coordinates are literally the native varying
physical-component signs at the corresponding marked component indices. -/
theorem signData_sign_eq_actualComponentSigns
    (E : HeightEnsemble seeds) (h : E.Config) (i : ι) :
    E.signData.sign h i =
      actualComponentSigns (goodSeeds_markedSeeds E h)
        (componentIndex (goodSeeds_markedSeeds E h) (markedIndex E i)) := by
  rw [PinnedE3.actualComponentSigns_componentIndex_bool]
  change HeightEnsemble.spinBool (oddSpin h.1.1 (seeds i)) =
    HeightEnsemble.spinBool (oddSpin (normalizedHeight (environment h.1)) (seeds i))
  rw [normalizedHeight_environment]

/-- The coefficients used by the finite native kernel are in the repaired
coherence class: they read signs only through the marked physical-component
indices and all other information is selected-field covariant. -/
theorem selectedFieldCoherent_markedSignPullback
    (E : HeightEnsemble seeds) (G : (ι → Bool) → ℝ) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds (markedSeeds E) ω)
      (ε : physicalComponents (markedSeeds E) h → Bool) =>
      G (fun i => ε (componentIndex h (markedIndex E i)))) := by
  intro ω η hω hη hgeom ε
  apply congrArg G
  funext i
  exact (transportSigns_componentIndex hgeom hω hη ε (markedIndex E i)).symm

/-- A sign-only coefficient is automatically coherent on one conditioned
complete-selected-field fibre. The left average uses native
`actualComponentSigns`; no independent sign seed is sampled. -/
theorem expect_conditioned_native_signPullback [DecidableEq ι]
    (E : HeightEnsemble seeds) (g : Lattice → ℤ)
    [Nonempty (E.condition g).Config] (G : (ι → Bool) → ℝ) :
    (𝔼 h : (E.condition g).Config,
      G (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
        (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
          (markedIndex (E.condition g) i)))) =
      (𝔼 ε : ι → Bool, G ε) := by
  have hfun :
      (fun h : (E.condition g).Config =>
        G (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
          (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
            (markedIndex (E.condition g) i)))) =
      (fun h => G ((E.condition g).signData.sign h)) := by
    funext h
    congr 1
    funext i
    exact (signData_sign_eq_actualComponentSigns (E.condition g) h i).symm
  rw [hfun]
  exact SquareIce.FiniteSignAction.expect_comp_sign (E.condition g).signData G

/-- Measure form with genuine two-sided integrability. The measure is the
normalized uniform law on a nonempty finite selected-field fibre; no
zero-denominator conditional measure or default-valued integral is used. -/
theorem integral_conditioned_native_signPullback [DecidableEq ι]
    (E : HeightEnsemble seeds) (g : Lattice → ℤ)
    [Nonempty (E.condition g).Config]
    [MeasurableSpace (E.condition g).Config]
    [MeasurableSingletonClass (E.condition g).Config]
    (G : (ι → Bool) → ℝ) :
    let μ := (PMF.uniformOfFintype (E.condition g).Config).toMeasure
    Integrable
        (fun h : (E.condition g).Config =>
          G (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
            (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
              (markedIndex (E.condition g) i)))) μ ∧
      Integrable (fun _ : (E.condition g).Config => (𝔼 ε : ι → Bool, G ε)) μ ∧
      (∫ h : (E.condition g).Config,
          G (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
            (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
              (markedIndex (E.condition g) i))) ∂μ) =
        ∫ _ : (E.condition g).Config, (𝔼 ε : ι → Bool, G ε) ∂μ := by
  dsimp only
  have hfun :
      (fun h : (E.condition g).Config =>
        G (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
          (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
            (markedIndex (E.condition g) i)))) =
      (fun h => G ((E.condition g).signData.sign h)) := by
    funext h
    congr 1
    funext i
    exact (signData_sign_eq_actualComponentSigns (E.condition g) h i).symm
  have h := PinnedE3.integral_signObservable_of_flip_invariant
    (E.condition g).signData (fun _ ε => G ε) (by
      intro i ω ε
      rfl)
  rw [hfun]
  exact ⟨Integrable.of_finite, Integrable.of_finite, h.2.2⟩

/-- Exact joint sign-vector law in the native marked physical-component
coordinates. Every prescribed Boolean vector has probability `2^(-|ι|)` in
each nonempty complete-selected-field fibre. -/
theorem expect_conditioned_native_sign_fiber [DecidableEq ι]
    (E : HeightEnsemble seeds) (g : Lattice → ℤ)
    [Nonempty (E.condition g).Config] (σ : ι → Bool) :
    (𝔼 h : (E.condition g).Config,
      (if (fun i => actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
          (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
            (markedIndex (E.condition g) i))) = σ then (1 : ℝ) else 0)) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  rw [expect_conditioned_native_signPullback E g
    (fun ε => if ε = σ then (1 : ℝ) else 0)]
  simp [Fintype.card_bool]

end HeightEnsembleBridge


end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
