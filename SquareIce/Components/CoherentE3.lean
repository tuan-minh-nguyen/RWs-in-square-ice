import SquareIce.Components.PinnedFlatStarE3
import SquareIce.Components.ActualComponentLocality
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

/-- Selected even spins at a particular face depend only on `selectedField`. -/
lemma evenSpin_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {u : Lattice} (hu : EvenFace u) :
    evenSpin (normalizedHeight ω) u = evenSpin (normalizedHeight η) u := by
  exact congrFun hgeom ⟨u, hu⟩

/-- The component boundary form is selected-field measurable in the strong
pointwise sense: equal selected fields give literally equal forms. -/
lemma componentForm_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice) :
    componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed) =
      componentForm 1 (evenSpin (normalizedHeight η))
        (complementComponent (normalizedHeight η) seed) := by
  have hcomp := complementComponent_eq_of_selectedField_eq hgeom seed
  funext u v
  by_cases hu : EvenFace u
  · by_cases hv : v ∈ complementComponent (normalizedHeight ω) seed
    · have hv' : v ∈ complementComponent (normalizedHeight η) seed := by
        rw [← hcomp]; exact hv
      simp [componentForm, hu, hv, hv', evenSpin_eq_of_selectedField_eq hgeom hu]
    · have hv' : v ∉ complementComponent (normalizedHeight η) seed := by
        rw [← hcomp]; exact hv
      simp [componentForm, hu, hv, hv']
  · by_cases hv : EvenFace v
    · by_cases huC : u ∈ complementComponent (normalizedHeight ω) seed
      · have huC' : u ∈ complementComponent (normalizedHeight η) seed := by
          rw [← hcomp]; exact huC
        simp [componentForm, hu, hv, huC, huC',
          evenSpin_eq_of_selectedField_eq hgeom hv]
      · have huC' : u ∉ complementComponent (normalizedHeight η) seed := by
          rw [← hcomp]; exact huC
        simp [componentForm, hu, hv, huC, huC']
    · simp [componentForm, hu, hv]

/-- The canonical finite-component primitive is fixed by the selected field. -/
lemma componentPotential_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) (z : Lattice) :
    componentPotential (normalizedHeight ω) seed hω z =
      componentPotential (normalizedHeight η) seed hη z := by
  have hform := componentForm_eq_of_selectedField_eq hgeom seed
  have hgrad : HasGradient (componentPotential (normalizedHeight η) seed hη)
      (componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed)) := by
    rw [hform]
    exact componentPotential_gradient _ _ _
  exact congrFun (finiteSupported_primitive_unique
    (componentPotential_gradient (normalizedHeight ω) seed hω) hgrad
    (componentPotential_finite (normalizedHeight ω) seed hω)
    (componentPotential_finite (normalizedHeight η) seed hη)) z

/-- The deleted-edge dual fill is fixed by the selected field. -/
lemma dualFill_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) :
    dualFill (normalizedHeight ω) seed hω = dualFill (normalizedHeight η) seed hη := by
  have hcomp : complementComponent (normalizedHeight η) seed =
      complementComponent (normalizedHeight ω) seed :=
    (complementComponent_eq_of_selectedField_eq hgeom seed).symm
  have ha := exterior_anchor_eq_of_component_eq hω hη hcomp
  have hform := componentForm_eq_of_selectedField_eq hgeom seed
  have hedge {u v : Lattice} (_huv : Adjacent u v) :
      componentForm 1 (evenSpin (normalizedHeight ω))
          (complementComponent (normalizedHeight ω) seed) u v =
        componentForm 1 (evenSpin (normalizedHeight η))
          (complementComponent (normalizedHeight η) seed) u v :=
    congrFun (congrFun hform u) v
  ext z
  change (¬ ZeroConnected _ z _) ↔ (¬ ZeroConnected _ z _)
  rw [← ha]
  exact not_congr (zeroConnected_iff_of_adjacent hedge z _)

/-- The native dual radius is fixed by the selected field. -/
lemma dualRadius_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) :
    dualRadius (normalizedHeight ω) seed hω = dualRadius (normalizedHeight η) seed hη := by
  unfold dualRadius planeFill
  rw [dualFill_eq_of_selectedField_eq hgeom seed hω hη]

/-- Marked physical components depend only on the selected field. -/
lemma physicalComponent_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i : s) :
    physicalComponent hω i = physicalComponent hη i := by
  ext j
  constructor
  · intro hj
    have hj' := (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hω i.1 i.2) j).mp hj
    apply (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hη i.1 i.2) j).mpr
    rwa [← complementComponent_eq_of_selectedField_eq hgeom i.1.1]
  · intro hj
    have hj' := (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hη i.1 i.2) j).mp hj
    apply (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hω i.1 i.2) j).mpr
    rwa [complementComponent_eq_of_selectedField_eq hgeom i.1.1]

/-- The whole varying physical-component family is selected-field covariant. -/
lemma physicalComponents_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) :
    physicalComponents s hω = physicalComponents s hη := by
  ext C
  unfold physicalComponents
  constructor
  · intro hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image.mpr
      ⟨i, hi, (physicalComponent_eq_of_selectedField_eq hgeom hω hη i).symm⟩
  · intro hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image.mpr
      ⟨i, hi, physicalComponent_eq_of_selectedField_eq hgeom hω hη i⟩

/-- Transport signs along equal selected geometry, preserving each underlying
physical component rather than permuting component labels. -/
def transportSigns {ω η : Environment} {s : Finset OddFaceIndex}
    {hω : GoodSeeds s ω} {hη : GoodSeeds s η}
    (hcomp : physicalComponents s hω = physicalComponents s hη)
    (ε : physicalComponents s hω → Bool) : physicalComponents s hη → Bool :=
  fun c => ε ⟨c.1, Eq.mpr
    (congrArg (fun f : Finset (Finset OddFaceIndex) => c.1 ∈ f) hcomp) c.2⟩

@[simp] lemma transportSigns_componentIndex {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (ε : physicalComponents s hω → Bool) (i : s) :
    transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε
        (componentIndex hη i) = ε (componentIndex hω i) := by
  unfold transportSigns componentIndex
  congr 1
  apply Subtype.ext
  exact (physicalComponent_eq_of_selectedField_eq hgeom hω hη i).symm

/-- A coefficient is coherent precisely when it is blind to all non-selected
information after the native varying sign space is canonically transported. -/
def SelectedFieldCoherent {s : Finset OddFaceIndex}
    (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ) : Prop :=
  ∀ {ω η : Environment} (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hgeom : selectedField ω = selectedField η) (ε : physicalComponents s hω → Bool),
    F hω ε = F hη (transportSigns
      (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε)

/-- A bounded observable in the repaired coefficient class. This structure
contains no assertion about the sign law of any measure. -/
structure SelectedSignObservable (s : Finset OddFaceIndex) (K : ℝ) where
  apply : ∀ {ω : Environment} (h : GoodSeeds s ω),
    (physicalComponents s h → Bool) → ℝ
  bounded : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |apply h ε| ≤ K
  coherent : SelectedFieldCoherent apply

/-- Multiplication preserves selected-field coherence. -/
lemma SelectedFieldCoherent.mul {s : Finset OddFaceIndex}
    {F G : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ}
    (hF : SelectedFieldCoherent F) (hG : SelectedFieldCoherent G) :
    SelectedFieldCoherent (fun h ε => F h ε * G h ε) := by
  intro ω η hω hη hgeom ε
  change F hω ε * G hω ε =
    F hη (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) *
      G hη (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε)
  exact congrArg₂ (· * ·) (hF hω hη hgeom ε) (hG hω hη hgeom ε)

/-- The sign-free normalized summand is selected-field covariant on a good
marked cylinder. -/
lemma unsignedNormalizedSummand_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i : s) (x : Lattice) :
    unsignedNormalizedSummand i.1 x ω = unsignedNormalizedSummand i.1 x η := by
  have hcomp := complementComponent_eq_of_selectedField_eq hgeom i.1.1
  unfold unsignedNormalizedSummand componentMultiplicity
  rw [hcomp]
  rw [componentPotentialOrZero_of_finite (hω i.1 i.2),
    componentPotentialOrZero_of_finite (hη i.1 i.2),
    componentPotential_eq_of_selectedField_eq hgeom i.1.1 (hω i.1 i.2) (hη i.1 i.2)]

/-- Radius activity is fixed by selected geometry. -/
lemma radiusActiveAt_iff_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (t : ℝ) (i : s) (x : Lattice) :
    RadiusActiveAt t i.1 x ω ↔ RadiusActiveAt t i.1 x η := by
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    have hCeq : hC = hω i.1 i.2 := Subsingleton.elim _ _
    subst hCeq
    refine ⟨hη i.1 i.2, ?_, ?_, ?_⟩
    · rw [← componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu
  · rintro ⟨hC, hp, hl, hu⟩
    have hCeq : hC = hη i.1 i.2 := Subsingleton.elim _ _
    subst hCeq
    refine ⟨hω i.1 i.2, ?_, ?_, ?_⟩
    · rw [componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu

/-- The conditional normalized band, including its varying physical-component
index type, is an admissible selected-field coefficient. -/
theorem selectedFieldCoherent_conditionalNormalizedBand (t : ℝ)
    (s : Finset OddFaceIndex) (x : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) =>
      conditionalNormalizedBand t s h x) := by
  intro ω η hω hη hgeom ε
  unfold conditionalNormalizedBand
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hactive : RadiusActiveAt t i.1 x ω
  · have hactive' : RadiusActiveAt t i.1 x η :=
      (radiusActiveAt_iff_of_selectedField_eq hgeom hω hη t i x).mp hactive
    simp only [hactive, hactive', if_true]
    rw [unsignedNormalizedSummand_eq_of_selectedField_eq hgeom hω hη i x,
      transportSigns_componentIndex hgeom hω hη ε i]
  · have hnot : ¬ RadiusActiveAt t i.1 x η :=
      (radiusActiveAt_iff_of_selectedField_eq hgeom hω hη t i x).not.mp hactive
    simp [hactive, hnot]

/-- The actual cross-band coefficient used by the old consumer is coherent;
only the quantifier over arbitrary coefficients needed repair. -/
theorem selectedFieldCoherent_bandProduct (tm tn : ℝ)
    (s : Finset OddFaceIndex) (x y : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) ε =>
      conditionalNormalizedBand tm s h x ε * conditionalNormalizedBand tn s h y ε) :=
  SelectedFieldCoherent.mul
    (selectedFieldCoherent_conditionalNormalizedBand tm s x)
    (selectedFieldCoherent_conditionalNormalizedBand tn s y)

/-- Bundle one native normalized band with its already established bound and
the new coherence proof. -/
noncomputable def conditionalBandObservable (t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) : SelectedSignObservable s ((s.card : ℝ) * (2 * |t|)) where
  apply h := conditionalNormalizedBand t s h x
  bounded h ε := E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le t s h x ε
  coherent := selectedFieldCoherent_conditionalNormalizedBand t s x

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
