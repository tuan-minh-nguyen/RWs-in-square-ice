import SquareIce.Probability.PositiveRetainedTwoSearch

set_option warningAsError true
set_option autoImplicit false

/-!
# Why raw charged two-search fields are not a protected common-interior process

The retained two-search law keeps two exact signed posterior fields, but those
fields are sampled separately on each retained history.  On the explicit flat
history, changing the smaller interior from the positive to the negative
alternating height changes neither the history nor the source law.  It does
change the raw colour inside the common selected cap.  Thus a history-only
success predicate containing that cap cannot be used with the raw charged
fields to discharge `ProtectedHistoryInput.commonAgreement`.

This is a concrete obstruction to identifying the existing charged pair with
the desired protected process.  A common-interior resampling construction is
still required; this file does not claim to provide one.
-/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory

namespace SquareIce.RaySpinka.CoherentProtectedProcess

open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.RetainedHistorySecondOutsideIn
open SquareIce.RaySpinka.PositiveRetainedTwoSearch

noncomputable section

local instance coherentProtectedPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The other alternating height on an even-boundary domain.  It has the same
zero boundary but the opposite sign at every odd vertex. -/
def negativeAlternatingHeight {E : Finset Lattice} (hE : EvenBoundary E) :
    Height01 E where
  val := fun v => -(FiniteHeight.height01 v.1)
  property := by
    constructor
    · intro v w hvw
      have h := (positiveAlternatingHeight E).2.1 v w hvw
      change |-FiniteHeight.height01 v.1 - -FiniteHeight.height01 w.1| = 1
      rw [show -FiniteHeight.height01 v.1 - -FiniteHeight.height01 w.1 =
        -(FiniteHeight.height01 v.1 - FiniteHeight.height01 w.1) by ring,
        abs_neg]
      exact h
    · intro v hv
      change -(FiniteHeight.height01 v.1) = FiniteHeight.height01 v.1
      have he := hE v hv
      simp [FiniteHeight.height01, he]

/-- Raw modular colour of a signed finite height inside its actual carrier.
The exterior value is irrelevant to the obstruction, which occurs inside the
selected cap. -/
def chargedHeightColor {D : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (x : AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    Lattice → ZMod 3 :=
  fun z => if hz : z ∈ D then (x.1.1 ⟨z, hz⟩ : ZMod 3) else 0

@[simp] theorem chargedHeightColor_toAmbient {D : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (h : Height01 D) {z : Lattice} (hz : z ∈ D) :
    chargedHeightColor (toAmbient hM h) z = (h.1 ⟨z, hz⟩ : ZMod 3) := by
  simp [chargedHeightColor, hz, toAmbient, planarOfHeight01]

/-- The embedding of an actual finite height into the common bounded signed
carrier is injective. -/
theorem toAmbient_injective {D : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)] :
    Function.Injective (toAmbient hM) := by
  intro g h heq
  apply Subtype.ext
  funext v
  have hv := congrArg (fun x : AmbientSigned (D := (D : Set Lattice)) (M := M) =>
    x.1.1 ⟨v.1, v.2⟩) heq
  exact hv

/-- Canonical full-plane raw colour of an ambient signed field. Whenever the
field is an actual finite height, this is exactly the canonical alternating
extension of `heightToColor`; no surrogate boundary or normalized height is
inserted. Other fields receive the ordinary alternating colouring. -/
noncomputable def sourceColorOfAmbient {D : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (x : AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    Lattice → ZMod 3 := by
  classical
  exact if hx : ∃ h : Height01 D, toAmbient hM h = x then
    extendColor D (heightToColor D (Classical.choose hx))
  else
    alternatingColor 0 1

@[simp] theorem sourceColorOfAmbient_toAmbient {D : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (h : Height01 D) {z : Lattice} (hz : z ∈ D) :
    sourceColorOfAmbient hM (toAmbient hM h) z = (h.1 ⟨z, hz⟩ : ZMod 3) := by
  classical
  let hex : ∃ g : Height01 D, toAmbient hM g = toAmbient hM h := ⟨h, rfl⟩
  rw [sourceColorOfAmbient, dif_pos hex]
  have hchosen : Classical.choose hex = h :=
    toAmbient_injective hM (Classical.choose_spec hex)
  rw [hchosen, ← extendHeight_color]
  simp [extendHeight, hz]

@[simp] theorem positiveLowObservation_apply_of_mem {D E : Finset Lattice}
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) {z : Lattice} (hz : z ∈ E) :
    (positiveLowObservation hED hD hE k).1.1 ⟨z, hED hz⟩ = k.1 ⟨z, hz⟩ := by
  simp [positiveLowObservation, pad, paddedValue, hz]

@[simp] theorem positiveHighObservation_apply_of_mem {D E : Finset Lattice}
    (hED : E ⊆ D) {z : Lattice} (hz : z ∈ D) :
    (positiveHighObservation hED).1.1 ⟨z, hz⟩ = FiniteHeight.height01 z := rfl

/-- The literal two-search common-cap event, read from the retained history:
both actual selectors choose the same cap, both searches have stopped, and its
whole boundary has been observed.  The two charged fields are not inspected. -/
def twoSearchCommonCapSuccess {D E : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) : ℕ →
      (OrderedObservationState (D : Set Lattice) M ×
        AmbientSigned (D := (D : Set Lattice)) (M := M) ×
        AmbientSigned (D := (D : Set Lattice)) (M := M)) → Prop :=
  fun _ ω =>
    possible E hF a root ha (fun _ => True) (fun z => z = 0) ω.1 = some E ∧
    secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) ω.1 = some E ∧
    nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) ω.1 = none ∧
    secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) ω.1 = none ∧
    bd E ⊆ observedIn E ω.1

/-- The raw two-field colour map of a retained charged sample. -/
def flatHistoryColors {D : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (ω : OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    (Lattice → ZMod 3) × (Lattice → ZMod 3) :=
  (chargedHeightColor ω.2.1, chargedHeightColor ω.2.2)

/-- Canonical raw full-plane source colours of a retained charged sample. -/
noncomputable def historySourceColors {D : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (ω : OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    (Lattice → ZMod 3) × (Lattice → ZMod 3) :=
  (sourceColorOfAmbient hM ω.2.1, sourceColorOfAmbient hM ω.2.2)

/-- A positive-mass sample of the positive-initial-parameter law whose low
interior is the negative alternating height.  The initial parameter occurs
only in a proof field of the initial state, so both parameters give the same
literal law and the same retained terminal history. -/
def negativeFlatSample {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E) :
    OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) :=
  (positiveFlatState hM hED hD hE (positiveAlternatingHeight E),
    toAmbient hM (positiveLowObservation hED hD hE
      (negativeAlternatingHeight hE)).1,
    toAmbient hM (positiveHighObservation hED).1)

theorem negativeFlatSample_charged_mass_ne_zero {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) (n : ℕ) :
    retainedTwoSearchChargedHistory hM hED hD hE (positiveAlternatingHeight E)
      hED hF a root ha (fun _ => True) (fun z => z = 0) n
      (negativeFlatSample hM hED hD hE) ≠ 0 := by
  exact positiveFlatState_retainedTwoSearch_atom hM hED hD hE hF
    (negativeAlternatingHeight hE) a root ha hroot n

theorem negativeFlatSample_twoSearchCommonCapSuccess
    {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) (i : ℕ) :
    twoSearchCommonCapSuccess hED hF a root ha i
      (negativeFlatSample hM hED hD hE) := by
  exact positiveFlatState_twoSearch_commonCap hM hED hD hE hF
    (positiveAlternatingHeight E) a root ha hroot

/-- The witness has distinct raw colours at an odd point of the selected cap. -/
theorem negativeFlatSample_colors_ne {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    {z : Lattice} (hz : z ∈ E) (hzodd : ¬ EvenVertex z) :
    (flatHistoryColors (negativeFlatSample hM hED hD hE)).1 z ≠
      (flatHistoryColors (negativeFlatSample hM hED hD hE)).2 z := by
  rw [show (flatHistoryColors (negativeFlatSample hM hED hD hE)).1 z =
      chargedHeightColor
        (toAmbient hM (positiveLowObservation hED hD hE
          (negativeAlternatingHeight hE)).1) z from rfl,
    chargedHeightColor_toAmbient hM _ (hED hz),
    show (flatHistoryColors (negativeFlatSample hM hED hD hE)).2 z =
      chargedHeightColor (toAmbient hM (positiveHighObservation hED).1) z from rfl,
    chargedHeightColor_toAmbient hM _ (hED hz),
    positiveLowObservation_apply_of_mem hED hD hE _ hz,
    positiveHighObservation_apply_of_mem hED (hED hz)]
  change (((-(FiniteHeight.height01 z) : ℤ) : ZMod 3) ≠
    ((FiniteHeight.height01 z : ℤ) : ZMod 3))
  simp only [FiniteHeight.height01, if_neg hzodd]
  decide

/-- The same disagreement after applying the canonical raw source extension
`extendColor (heightToColor ...)` to both actual posterior heights. -/
theorem negativeFlatSample_sourceColors_ne {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    {z : Lattice} (hz : z ∈ E) (hzodd : ¬ EvenVertex z) :
    (historySourceColors hM (negativeFlatSample hM hED hD hE)).1 z ≠
      (historySourceColors hM (negativeFlatSample hM hED hD hE)).2 z := by
  rw [show (historySourceColors hM (negativeFlatSample hM hED hD hE)).1 z =
      sourceColorOfAmbient hM
        (toAmbient hM (positiveLowObservation hED hD hE
          (negativeAlternatingHeight hE)).1) z from rfl,
    sourceColorOfAmbient_toAmbient hM _ (hED hz),
    show (historySourceColors hM (negativeFlatSample hM hED hD hE)).2 z =
      sourceColorOfAmbient hM (toAmbient hM (positiveHighObservation hED).1) z from rfl,
    sourceColorOfAmbient_toAmbient hM _ (hED hz),
    positiveLowObservation_apply_of_mem hED hD hE _ hz,
    positiveHighObservation_apply_of_mem hED (hED hz)]
  change (((-(FiniteHeight.height01 z) : ℤ) : ZMod 3) ≠
    ((FiniteHeight.height01 z : ℤ) : ZMod 3))
  simp only [FiniteHeight.height01, if_neg hzodd]
  decide

/-- Exact `commonAgreement` field shape: it is impossible on the raw charged
pair when success is the literal two-search common-cap event and the common
primed domain is that cap.  The counterexample sample has nonzero source mass
by the preceding theorem, so this is not an empty-support or zero-probability
artefact. -/
theorem not_twoSearchCommonCap_commonAgreement {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E)
    {z : Lattice} (hz : z ∈ E) (hzodd : ¬ EvenVertex z)
    (hcommon : ∀ i (ω : OrderedObservationState (D : Set Lattice) M ×
        AmbientSigned (D := (D : Set Lattice)) (M := M) ×
        AmbientSigned (D := (D : Set Lattice)) (M := M)) F,
      twoSearchCommonCapSuccess hED hF a root ha i ω →
      (fun _ _ => some E) i ω = some F →
      ∀ w ∈ F, (flatHistoryColors ω).1 w = (flatHistoryColors ω).2 w) : False := by
  apply negativeFlatSample_colors_ne hM hED hD hE hz hzodd
  exact hcommon 0 (negativeFlatSample hM hED hD hE) E
    (negativeFlatSample_twoSearchCommonCapSuccess hM hED hD hE hF
      a root ha hroot 0) rfl z hz

/-- Canonical-source-map form of the obstruction. This is the version used by
the protected-record client: both colours are genuine alternating extensions
of the actual finite posterior heights. -/
theorem not_twoSearchCommonCap_sourceColorAgreement {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E)
    {z : Lattice} (hz : z ∈ E) (hzodd : ¬ EvenVertex z)
    (hcommon : ∀ i (ω : OrderedObservationState (D : Set Lattice) M ×
        AmbientSigned (D := (D : Set Lattice)) (M := M) ×
        AmbientSigned (D := (D : Set Lattice)) (M := M)) F,
      twoSearchCommonCapSuccess hED hF a root ha i ω →
      (fun _ _ => some E) i ω = some F →
      ∀ w ∈ F, (historySourceColors hM ω).1 w = (historySourceColors hM ω).2 w) :
    False := by
  apply negativeFlatSample_sourceColors_ne hM hED hD hE hz hzodd
  exact hcommon 0 (negativeFlatSample hM hED hD hE) E
    (negativeFlatSample_twoSearchCommonCapSuccess hM hED hD hE hF
      a root ha hroot 0) rfl z hz

end

end SquareIce.RaySpinka.CoherentProtectedProcess
