import SquareIce.Probability.RaySpinkaCoherentProtectedObstruction

set_option warningAsError true

/-!
# Joint common-interior resampling on a successful retained cap

Given two successful stopped maximal-domain fibres on the same zero-boundary
cap, this module samples their two signed exteriors with the original product
law and then uses one common normalized interior sample.  The output is not
the original independently charged pair.  Exact selection-posterior mixture
identities give both original marginals, while the exterior pair remains a
product law.  This is the finite Step-3 operation; it is not a positive
success estimate, a later-history kernel, a protected infinite process, or O1.
-/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SuccessfulCapInterior

open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.MaximalDomainCommonInteriorClient
open SquareIce.RaySpinka.RetainedHistorySecondOutsideIn
open SquareIce.RaySpinka.PositiveRetainedTwoSearch
open SquareIce.RaySpinka.CoherentProtectedProcess

noncomputable section
local instance successfulCapPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

section SharedInterior

variable {D E : Finset Lattice} {S T : Set D} {b c : D → ℤ}
variable (hED : E ⊆ D) (hE : EvenBoundary E)
variable [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
variable [Fintype (ObservedHeight T c)] [Nonempty (ObservedHeight T c)]
variable [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- Retain both signed exteriors and use one common normalized interior.
`level` and `level'` are zero-boundary facts, not probability premises. -/
def sharedInteriorKernel
    (level : ∀ h : ObservedHeight S b, LevelOnBoundary hED h.1 0)
    (level' : ∀ h : ObservedHeight T c, LevelOnBoundary hED h.1 0) :
    PMF (Height01 D × Height01 D) :=
  (PMF.uniformOfFintype (ObservedHeight S b)).bind fun h =>
    (PMF.uniformOfFintype (ObservedHeight T c)).bind fun h' =>
      commonInteriorSplice hED hED hE h.1 h'.1 0 0 (level h) (level' h')

/-- Mixing the exact maximal-selection posteriors reconstructs the input
absolute-observation fibre. -/
private theorem bind_selection_posterior
    {F : Finset Lattice} {root a : Lattice}
    (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : Lattice → Prop) (p : ℤ → Prop) :
    (PMF.uniformOfFintype (ObservedHeight S b)).bind (fun h =>
      (uniformPosterior (reveal hF ha root P p S b)
        (reveal hF ha root P p S b h)).map Subtype.val) =
      (PMF.uniformOfFintype (ObservedHeight S b)).map Subtype.val := by
  have hmix := congrArg (PMF.map (fun h : ObservedHeight S b => h.1))
    (selectionReveal_bind_posterior (root := root) hF ha P p S b)
  rw [PMF.map_bind, PMF.bind_map] at hmix
  simpa only [Function.comp_def] using hmix

/-- The first output marginal is the original first absolute-observation
fibre, not merely its selected-domain sublaw. -/
theorem sharedInteriorKernel_fst
    {F : Finset Lattice} {root a : Lattice}
    (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : Lattice → Prop) (p : ℤ → Prop)
    (level : ∀ h : ObservedHeight S b, LevelOnBoundary hED h.1 0)
    (level' : ∀ h : ObservedHeight T c, LevelOnBoundary hED h.1 0)
    (selected : ∀ h : ObservedHeight S b,
      largestActual hF ha root P (heightGood p h.1) = some E)
    (retained : ∀ v ∈ S, Retained (E := E) v) :
    (sharedInteriorKernel hED hE level level').map Prod.fst =
      (PMF.uniformOfFintype (ObservedHeight S b)).map Subtype.val := by
  simp only [sharedInteriorKernel, PMF.map_bind]
  have hmap (h : ObservedHeight S b) (h' : ObservedHeight T c) :
      (commonInteriorSplice hED hED hE h.1 h'.1 0 0
        (level h) (level' h')).map Prod.fst =
        (uniformPosterior (reveal hF ha root P p S b)
          (reveal hF ha root P p S b h)).map Subtype.val := by
    exact commonInteriorSplice_selection_fst hF ha P p S b h hED hED hE
      0 0 (level h) (selected h) retained h'.1 (level' h')
  simp_rw [hmap]
  have hconst (h : ObservedHeight S b) :
      (PMF.uniformOfFintype (ObservedHeight T c)).bind (fun _ =>
        (uniformPosterior (reveal hF ha root P p S b)
          (reveal hF ha root P p S b h)).map Subtype.val) =
        (uniformPosterior (reveal hF ha root P p S b)
          (reveal hF ha root P p S b h)).map Subtype.val :=
    PMF.bind_const _ _
  simp_rw [hconst]
  exact bind_selection_posterior hF ha P p

/-- The second output marginal is the original second absolute-observation
fibre. -/
theorem sharedInteriorKernel_snd
    {F : Finset Lattice} {root a : Lattice}
    (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : Lattice → Prop) (p : ℤ → Prop)
    (level : ∀ h : ObservedHeight S b, LevelOnBoundary hED h.1 0)
    (level' : ∀ h : ObservedHeight T c, LevelOnBoundary hED h.1 0)
    (selected' : ∀ h : ObservedHeight T c,
      largestActual hF ha root P (heightGood p h.1) = some E)
    (retained' : ∀ v ∈ T, Retained (E := E) v) :
    (sharedInteriorKernel hED hE level level').map Prod.snd =
      (PMF.uniformOfFintype (ObservedHeight T c)).map Subtype.val := by
  simp only [sharedInteriorKernel, PMF.map_bind]
  have hmap (h : ObservedHeight S b) (h' : ObservedHeight T c) :
      (commonInteriorSplice hED hED hE h.1 h'.1 0 0
        (level h) (level' h')).map Prod.snd =
        (uniformPosterior (reveal hF ha root P p T c)
          (reveal hF ha root P p T c h')).map Subtype.val := by
    exact commonInteriorSplice_selection_snd hF ha P p T c h' hED hED hE
      0 0 (level' h') (selected' h') retained' h.1 (level h)
  simp_rw [hmap]
  have hconst :
      (PMF.uniformOfFintype (ObservedHeight S b)).bind (fun _ =>
        (PMF.uniformOfFintype (ObservedHeight T c)).bind (fun h' =>
          (uniformPosterior (reveal hF ha root P p T c)
            (reveal hF ha root P p T c h')).map Subtype.val)) =
        (PMF.uniformOfFintype (ObservedHeight T c)).bind (fun h' =>
          (uniformPosterior (reveal hF ha root P p T c)
            (reveal hF ha root P p T c h')).map Subtype.val) :=
    PMF.bind_const _ _
  rw [hconst]
  exact bind_selection_posterior hF ha P p

/-- Every output has literally the same normalized height and raw colour
throughout the common cap. -/
theorem mem_support_sharedInteriorKernel_agree
    (level : ∀ h : ObservedHeight S b, LevelOnBoundary hED h.1 0)
    (level' : ∀ h : ObservedHeight T c, LevelOnBoundary hED h.1 0)
    {q : Height01 D × Height01 D}
    (hq : q ∈ (sharedInteriorKernel hED hE level level').support) :
    (∀ v : E, q.1.1 ⟨v.1, hED v.2⟩ = q.2.1 ⟨v.1, hED v.2⟩) ∧
    (∀ v : E, (q.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
      (q.2.1 ⟨v.1, hED v.2⟩ : ZMod 3)) := by
  rw [sharedInteriorKernel, PMF.mem_support_bind_iff] at hq
  obtain ⟨h, _hh, hq⟩ := hq
  rw [PMF.mem_support_bind_iff] at hq
  obtain ⟨h', _hh', hq⟩ := hq
  have hn := commonInteriorSplice_normalized hED hED hE h.1 h'.1 0 0
    (level h) (level' h') hq
  have hc := commonInteriorSplice_colors hED hED hE h.1 h'.1 0 0
    (level h) (level' h') hq
  exact ⟨fun v => by simpa using hn v, hc⟩

/-- The complete signed exterior pair on the retained part of the cap. -/
def signedExteriorPair (q : Height01 D × Height01 D) :
    (RetainedVertex D E → ℤ) × (RetainedVertex D E → ℤ) :=
  (fun v => q.1.1 v.1, fun v => q.2.1 v.1)

/-- The shared interior does not correlate the two observed exteriors: their
joint law is exactly the product of the two original exterior pushforwards. -/
theorem sharedInteriorKernel_exterior
    (level : ∀ h : ObservedHeight S b, LevelOnBoundary hED h.1 0)
    (level' : ∀ h : ObservedHeight T c, LevelOnBoundary hED h.1 0) :
    (sharedInteriorKernel hED hE level level').map signedExteriorPair =
      (PMF.uniformOfFintype (ObservedHeight S b)).bind fun h =>
        (PMF.uniformOfFintype (ObservedHeight T c)).map fun h' =>
          (exteriorValues E S b h, exteriorValues E T c h') := by
  simp only [sharedInteriorKernel, PMF.map_bind]
  have hmap (h : ObservedHeight S b) (h' : ObservedHeight T c) :
      (commonInteriorSplice hED hED hE h.1 h'.1 0 0
        (level h) (level' h')).map signedExteriorPair =
        PMF.pure (exteriorValues E S b h, exteriorValues E T c h') := by
    rw [commonInteriorSplice, PMF.map_comp]
    have heq : (fun k : Height01 E => signedExteriorPair
        ((splice hED hE h.1 0 (level h) k).1,
          (splice hED hE h'.1 0 (level' h') k).1)) =
        (fun _ => (exteriorValues E S b h, exteriorValues E T c h')) := by
      funext k
      apply Prod.ext
      · funext v
        exact (splice hED hE h.1 0 (level h) k).2 v.1 v.2
      · funext v
        exact (splice hED hE h'.1 0 (level' h') k).2 v.1 v.2
    change (PMF.uniformOfFintype (Height01 E)).map (fun k : Height01 E =>
      signedExteriorPair ((splice hED hE h.1 0 (level h) k).1,
        (splice hED hE h'.1 0 (level' h') k).1)) = _
    rw [heq]
    exact PMF.map_const _ _
  simp_rw [hmap]
  rfl

end SharedInterior

section CapGeometry

variable {D E : Finset Lattice} {M : ℕ}
variable (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
variable (hED : E ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected E)
variable (a root : Lattice) (ha : a ∉ E)
variable (t : OrderedObservationState (D : Set Lattice) M)

/-- An actual height in the first observed fibre charges the corresponding
ambient posterior fibre. -/
private lemma ambient_mem_lowLaw
    (h : ObservedHeight t.observed t.low) :
    toAmbient hM h.1 ∈ t.lowLaw.support := by
  let x : ObservedFibre (M := M) t.observed t.low :=
    ⟨toAmbient hM h.1, h.2⟩
  let _ := t.low_nonempty
  change x.1 ∈ ((PMF.uniformOfFintype
    (ObservedFibre (M := M) t.observed t.low)).map Subtype.val).support
  exact (PMF.mem_support_map_iff _ _ _).2
    ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩

/-- An actual height in the second observed fibre charges the corresponding
ambient posterior fibre. -/
private lemma ambient_mem_highLaw
    (h : ObservedHeight t.observed t.high) :
    toAmbient hM h.1 ∈ t.highLaw.support := by
  let x : ObservedFibre (M := M) t.observed t.high :=
    ⟨toAmbient hM h.1, h.2⟩
  let _ := t.high_nonempty
  change x.1 ∈ ((PMF.uniformOfFintype
    (ObservedFibre (M := M) t.observed t.high)).map Subtype.val).support
  exact (PMF.mem_support_map_iff _ _ _).2
    ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩

omit [Admissible (boundedSignedData (D := (D : Set Lattice)) M)] in
private lemma completionGood_toAmbient (p : ℤ → Prop) (h : Height01 D) :
    completionGood p (toAmbient hM h) = heightGood p h := by
  funext v
  by_cases hv : v ∈ D
  · have hv' : v ∈ (D : Set Lattice) := hv
    simp [completionGood, toAmbient, heightGood, hv, hv', planarOfHeight01]
  · simp [completionGood, heightGood, hv]

section SelectedCap

include hM

/-- On the stopped second-search cap, every actual first posterior height has
the selected cap as its exact maximal domain. -/
theorem low_selected_of_successfulCap
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (h : ObservedHeight t.observed t.low) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) h.1) = some E := by
  have hlarge := secondSearch_stopped_option_eq_largestActual
    (fun _ hv => hED hv) hF a root ha (fun _ => True) (fun z => z = 0)
    t hsecondStop (ambient_mem_lowLaw hM t h)
  rw [hsecond] at hlarge
  rw [← completionGood_toAmbient hM (fun z => z = 0) h.1]
  exact hlarge.symm

/-- On the stopped first-search cap, every actual second posterior height has
that cap as its exact maximal domain. -/
theorem high_selected_of_successfulCap
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (h : ObservedHeight t.observed t.high) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) h.1) = some E := by
  have hy := ambient_mem_highLaw hM t h
  have ho := terminal_correct (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t
    (completionGood (fun z => z = 0) (toAmbient hM h.1)) hstop
    (highGood_of_completion (fun z => z = 0) t hy)
  rw [hfirst] at ho
  obtain ⟨hbd, hcap, hmax⟩ := ho
  rw [← completionGood_toAmbient hM (fun z => z = 0) h.1]
  cases hlargest : largestActual hF ha root (fun _ => True)
      (completionGood (fun z => z = 0) (toAmbient hM h.1)) with
  | none =>
      exact ((largestPossible_none_iff hF ha root (fun _ => True)
        (completionGood (fun z => z = 0) (toAmbient hM h.1)) E).mp
          hlargest ⟨E, actual_compatible E hcap⟩).elim
  | some G =>
      obtain ⟨hG, hGmax⟩ := largestActual_some hF ha hlargest
      have hGE : G ⊆ E := hmax G hG
      have hEG : E ⊆ G := hGmax E hcap
      exact congrArg some (Finset.Subset.antisymm hEG hGE).symm

end SelectedCap

/-- Exact maximal selection on a zero-predicate cap forces signed level zero
on the whole selected internal boundary. -/
theorem level_zero_of_selected (h : Height01 D)
    (selected : largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) h) = some E) :
    LevelOnBoundary hED h 0 := by
  intro v hv
  have hvbd : v.1 ∈ bd E := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hg := (largestActual_some hF ha selected).1.2.2.2 v.1 hvbd
  have hvD : v.1 ∈ D := hED v.2
  have hz : |h.1 ⟨v.1, hvD⟩| = 0 := by
    simpa [heightGood, hvD] using hg.2.2
  exact abs_eq_zero.mp hz

end CapGeometry

section ActualCapKernel

variable {D E : Finset Lattice} {M : ℕ}
variable (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
variable [Fintype (Height01 D)] [Fintype (Height01 E)] [Nonempty (Height01 E)]
variable (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
variable (hF : FiniteAlternating.FiniteSimplyConnected E)
variable (a root : Lattice) (ha : a ∉ E)
variable (t : OrderedObservationState (D : Set Lattice) M)

/-- The initial outer boundary remains observed at zero in both actual
posterior fibres. -/
def OuterBoundaryObserved (t : OrderedObservationState (D : Set Lattice) M) : Prop :=
  ∀ v ∈ internalBoundary D,
    let w : (D : Set Lattice) := ⟨v.1, v.2⟩
    w ∈ t.observed ∧ t.low w = 0 ∧ t.high w = 0

section BoundaryRepresentation

include hM hD

omit [Fintype (Height01 D)] in
private lemma lowObservedNonempty (hboundary : OuterBoundaryObserved t) :
    Nonempty (ObservedHeight t.observed t.low) := by
  let e := boundedObservedEquiv hM hD t.observed t.low
    (fun v hv => (hboundary v hv).1) (fun v hv => (hboundary v hv).2.1)
  exact ⟨e.symm (Classical.choice t.low_nonempty)⟩

omit [Fintype (Height01 D)] in
private lemma highObservedNonempty (hboundary : OuterBoundaryObserved t) :
    Nonempty (ObservedHeight t.observed t.high) := by
  let e := boundedObservedEquiv hM hD t.observed t.high
    (fun v hv => (hboundary v hv).1) (fun v hv => (hboundary v hv).2.2)
  exact ⟨e.symm (Classical.choice t.high_nonempty)⟩

private lemma lowLaw_eq_heightLaw (hboundary : OuterBoundaryObserved t)
    [Nonempty (ObservedHeight t.observed t.low)] :
    t.lowLaw = (PMF.uniformOfFintype (ObservedHeight t.observed t.low)).map
      (fun h => toAmbient hM h.1) := by
  let _ := t.low_nonempty
  exact observedSignedLaw_eq_map hM hD t.observed t.low
    (fun v hv => (hboundary v hv).1) (fun v hv => (hboundary v hv).2.1)

private lemma highLaw_eq_heightLaw (hboundary : OuterBoundaryObserved t)
    [Nonempty (ObservedHeight t.observed t.high)] :
    t.highLaw = (PMF.uniformOfFintype (ObservedHeight t.observed t.high)).map
      (fun h => toAmbient hM h.1) := by
  let _ := t.high_nonempty
  exact observedSignedLaw_eq_map hM hD t.observed t.high
    (fun v hv => (hboundary v hv).1) (fun v hv => (hboundary v hv).2.2)

end BoundaryRepresentation

section SuccessfulConstruction

include hM hD hE

/-- The Step-3 resampling attached to one successful stopped cap history.
Only the cap selectors, stopping facts, outer-boundary preservation and
old-observation retention enter; neither marginal equality nor agreement is
a premise. -/
def successfulCapHeightKernel
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t) : PMF (Height01 D × Height01 D) := by
  classical
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hboundary
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hboundary
  exact sharedInteriorKernel hED hE
    (fun h => level_zero_of_selected hED hF a root ha h.1
      (low_selected_of_successfulCap hM hED hF a root ha t hsecondStop hsecond h))
    (fun h => level_zero_of_selected hED hF a root ha h.1
      (high_selected_of_successfulCap hM hED hF a root ha t hstop hfirst h))

/-- Transport the successful joint height sample to the original bounded
signed carrier. -/
def successfulCapAmbientKernel
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t) :
    PMF (AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :=
  (successfulCapHeightKernel hM hED hD hE hF a root ha t
    hstop hsecondStop hfirst hsecond hboundary).map fun q =>
      (toAmbient hM q.1, toAmbient hM q.2)

/-- Exact original low posterior marginal on a genuinely retained successful
cap. -/
theorem successfulCapAmbientKernel_fst
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t)
    (hretained : ∀ v ∈ t.observed, Retained (E := E) v) :
    (successfulCapAmbientKernel hM hED hD hE hF a root ha t
      hstop hsecondStop hfirst hsecond hboundary).map Prod.fst = t.lowLaw := by
  classical
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hboundary
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hboundary
  let lev : ∀ h : ObservedHeight t.observed t.low, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (low_selected_of_successfulCap hM hED hF a root ha t hsecondStop hsecond h)
  let lev' : ∀ h : ObservedHeight t.observed t.high, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (high_selected_of_successfulCap hM hED hF a root ha t hstop hfirst h)
  calc
    _ = ((successfulCapHeightKernel hM hED hD hE hF a root ha t
        hstop hsecondStop hfirst hsecond hboundary).map Prod.fst).map
        (toAmbient hM) := by
      rw [successfulCapAmbientKernel, PMF.map_comp, PMF.map_comp]
      rfl
    _ = ((PMF.uniformOfFintype (ObservedHeight t.observed t.low)).map
        Subtype.val).map (toAmbient hM) := by
      rw [show successfulCapHeightKernel hM hED hD hE hF a root ha t
        hstop hsecondStop hfirst hsecond hboundary =
        sharedInteriorKernel hED hE lev lev' from rfl]
      exact congrArg (PMF.map (toAmbient hM))
        (sharedInteriorKernel_fst hED hE hF ha (fun _ => True) (fun z => z = 0)
          lev lev' (fun h => low_selected_of_successfulCap hM hED hF a root ha t
            hsecondStop hsecond h) hretained)
    _ = (PMF.uniformOfFintype (ObservedHeight t.observed t.low)).map
        (fun h => toAmbient hM h.1) := by rw [PMF.map_comp]; rfl
    _ = t.lowLaw := (lowLaw_eq_heightLaw hM hD t hboundary).symm

/-- Exact original high posterior marginal on the same successful cap. -/
theorem successfulCapAmbientKernel_snd
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t)
    (hretained : ∀ v ∈ t.observed, Retained (E := E) v) :
    (successfulCapAmbientKernel hM hED hD hE hF a root ha t
      hstop hsecondStop hfirst hsecond hboundary).map Prod.snd = t.highLaw := by
  classical
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hboundary
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hboundary
  let lev : ∀ h : ObservedHeight t.observed t.low, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (low_selected_of_successfulCap hM hED hF a root ha t hsecondStop hsecond h)
  let lev' : ∀ h : ObservedHeight t.observed t.high, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (high_selected_of_successfulCap hM hED hF a root ha t hstop hfirst h)
  calc
    _ = ((successfulCapHeightKernel hM hED hD hE hF a root ha t
        hstop hsecondStop hfirst hsecond hboundary).map Prod.snd).map
        (toAmbient hM) := by
      rw [successfulCapAmbientKernel, PMF.map_comp, PMF.map_comp]
      rfl
    _ = ((PMF.uniformOfFintype (ObservedHeight t.observed t.high)).map
        Subtype.val).map (toAmbient hM) := by
      rw [show successfulCapHeightKernel hM hED hD hE hF a root ha t
        hstop hsecondStop hfirst hsecond hboundary =
        sharedInteriorKernel hED hE lev lev' from rfl]
      exact congrArg (PMF.map (toAmbient hM))
        (sharedInteriorKernel_snd hED hE hF ha (fun _ => True) (fun z => z = 0)
          lev lev' (fun h => high_selected_of_successfulCap hM hED hF a root ha t
            hstop hfirst h) hretained)
    _ = (PMF.uniformOfFintype (ObservedHeight t.observed t.high)).map
        (fun h => toAmbient hM h.1) := by rw [PMF.map_comp]; rfl
    _ = t.highLaw := (highLaw_eq_heightLaw hM hD t hboundary).symm

/-- Both signed exteriors on the original ambient carrier. -/
def ambientSignedExteriorPair
    (q : AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    (RetainedVertex D E → ℤ) × (RetainedVertex D E → ℤ) :=
  (fun v => q.1.1.1 v.1, fun v => q.2.1.1 v.1)

/-- The output exterior pair is exactly the product of the two original
ambient-posterior exterior pushforwards. -/
theorem successfulCapAmbientKernel_exterior
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t) :
    (successfulCapAmbientKernel hM hED hD hE hF a root ha t
      hstop hsecondStop hfirst hsecond hboundary).map ambientSignedExteriorPair =
      t.lowLaw.bind fun x => t.highLaw.map fun y =>
        ((fun v : RetainedVertex D E => x.1.1 v.1),
          (fun v : RetainedVertex D E => y.1.1 v.1)) := by
  classical
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hboundary
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hboundary
  let lev : ∀ h : ObservedHeight t.observed t.low, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (low_selected_of_successfulCap hM hED hF a root ha t hsecondStop hsecond h)
  let lev' : ∀ h : ObservedHeight t.observed t.high, LevelOnBoundary hED h.1 0 :=
    fun h => level_zero_of_selected hED hF a root ha h.1
      (high_selected_of_successfulCap hM hED hF a root ha t hstop hfirst h)
  change ((sharedInteriorKernel hED hE lev lev').map (fun q =>
    (toAmbient hM q.1, toAmbient hM q.2))).map ambientSignedExteriorPair = _
  calc
    _ = (sharedInteriorKernel hED hE lev lev').map signedExteriorPair := by
      rw [PMF.map_comp]
      rfl
    _ = (PMF.uniformOfFintype (ObservedHeight t.observed t.low)).bind fun h =>
        (PMF.uniformOfFintype (ObservedHeight t.observed t.high)).map fun h' =>
          (exteriorValues E t.observed t.low h,
            exteriorValues E t.observed t.high h') :=
      sharedInteriorKernel_exterior hED hE lev lev'
    _ = t.lowLaw.bind fun x => t.highLaw.map fun y =>
        ((fun v : RetainedVertex D E => x.1.1 v.1),
          (fun v : RetainedVertex D E => y.1.1 v.1)) := by
      rw [lowLaw_eq_heightLaw hM hD t hboundary,
        highLaw_eq_heightLaw hM hD t hboundary]
      simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
      rfl

/-- Common raw height and colour agreement on the complete selected cap. -/
theorem mem_support_successfulCapAmbientKernel_agree
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hboundary : OuterBoundaryObserved t)
    {q : AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hq : q ∈ (successfulCapAmbientKernel hM hED hD hE hF a root ha t
      hstop hsecondStop hfirst hsecond hboundary).support) :
    (∀ v : E, q.1.1.1 ⟨v.1, hED v.2⟩ = q.2.1.1 ⟨v.1, hED v.2⟩) ∧
    (∀ v : E, (q.1.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
      (q.2.1.1 ⟨v.1, hED v.2⟩ : ZMod 3)) := by
  classical
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hboundary
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hboundary
  rw [successfulCapAmbientKernel, PMF.mem_support_map_iff] at hq
  obtain ⟨g, hg, rfl⟩ := hq
  have ha := mem_support_sharedInteriorKernel_agree hED hE _ _ hg
  exact ha

end SuccessfulConstruction

end ActualCapKernel

section SearchRetention

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [SquareIce.RaySpinkaPlanarFKG.Admissible (boundedSignedData (D := D) M)]

/-- Every observation of the ordinary outside-in exploration is initial or a
query in its prescribed cap. -/
theorem explore_observed_mem_or_mem_cap {F : Finset V}
    (hFD : ∀ v ∈ F, v ∈ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : V) (ha : a ∉ F) (P : V → Prop) (p : ℤ → Prop) (n : ℕ)
    (s : OrderedObservationState D M) {t : OrderedObservationState D M}
    (ht : t ∈ (explore (nextSite F hFD hF a root ha P p) n s).support) :
    ∀ v : D, v ∈ t.observed → v ∈ s.observed ∨ v.1 ∈ F := by
  induction n generalizing s t with
  | zero =>
      change t ∈ (PMF.pure s).support at ht
      have he := (PMF.mem_support_pure_iff _ _).mp ht
      subst t
      exact fun v hv => Or.inl hv
  | succ n ih =>
      let choose : OrderedObservationState D M → Option D := nextSite F hFD hF a root ha P p
      cases hq : choose s with
      | none =>
          rw [explore_of_stopped choose s hq] at ht
          have he := (PMF.mem_support_pure_iff _ _).mp ht
          subst t
          exact fun v hv => Or.inl hv
      | some v =>
          have hq' : nextSite F hFD hF a root ha P p s = some v := hq
          obtain ⟨hvF, hv, _⟩ := nextSite_some_spec hFD hF a root ha P p s hq'
          have hv' : v ∉ s.observed := hv
          change t ∈ (explore choose (n + 1) s).support at ht
          simp only [explore, OrderedObservationState.step, hq, dif_pos hv'] at ht
          obtain ⟨u, hu, hut⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
          obtain ⟨hueq, _⟩ := advance_support_spec s v hv' hu
          intro w hw
          rcases ih (s := u) (t := t) hut w hw with huw | hwF
          · rw [hueq] at huw
            rcases huw with he | hs
            · subst w
              exact Or.inr hvF
            · exact Or.inl hs
          · exact Or.inr hwF

end SearchRetention

section StoppedSecondRetention

variable {D E : Finset Lattice} {M : ℕ}
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
variable (hED : E ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected E)
variable (a root : Lattice) (ha : a ∉ E)

/-- Stopped form of second-stage exterior retention, with no fuel inequality.
The stopped selector itself supplies the terminal correctness certificate. -/
theorem secondOutsideInSearch_retained_of_stopped
    (n : ℕ) (s t : OrderedObservationState (D : Set Lattice) M)
    (ht : t ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support)
    (hstop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    {x : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hx : x ∈ t.lowLaw.support)
    (hcap : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E)
    (hinit : ∀ v : (D : Set Lattice), v ∈ s.observed →
      Retained (D := D) (E := E) ⟨v.1, v.2⟩) :
    ∀ v : (D : Set Lattice), v ∈ t.observed →
      Retained (D := D) (E := E) ⟨v.1, v.2⟩ := by
  have ho := secondSearch_stopped_outcome (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t hstop hx
  rw [hcap] at ho
  obtain ⟨hbd, hEa, _⟩ := ho
  intro v hv
  by_cases hold : v ∈ s.observed
  · exact hinit v hold
  · have hmem : v.1 ∈ E := by
      rcases secondOutsideInSearch_observed_mem_or_mem_cap (fun _ hv => hED hv)
        hF a root ha (fun _ => True) (fun z => z = 0) n s ht v hv with hs | he
      · exact (hold hs).elim
      · exact he
    have hvnew : v.1 ∈ observedIn E t :=
      (mem_observedIn v.2).mpr ⟨hmem, hv⟩
    have hnot : v.1 ∉ observedIn E s := by
      intro hm
      exact hold ((mem_observedIn v.2).mp hm).2
    have hprotect := secondOutsideInSearch_protects_low_posterior
      (fun _ hv => hED hv) hF a root ha (fun _ => True) (fun z => z = 0)
      n s ht hx v.1 hvnew hnot
    exact retained_of_not_strictInterior (E := E) (hprotect.2 E hEa)

end StoppedSecondRetention

section RetainedTwoSearchGeometry

variable {D E : Finset Lattice} {M : ℕ}
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
variable [Fintype (Height01 D)] [Nonempty (Height01 D)]
variable (hED : E ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected E)
variable (a root : Lattice) (ha : a ∉ E)

omit [Fintype (Height01 D)] [Nonempty (Height01 D)] in
/-- A final high posterior still belongs to the first stopped posterior,
because both absolute observations are retained by the second search. -/
theorem highLaw_first_of_second_support {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (n : ℕ) (s t : OrderedObservationState (D : Set Lattice) M)
    (ht : t ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support)
    (y : AmbientSigned (D := (D : Set Lattice)) (M := M))
    (hy : y ∈ t.highLaw.support) : y ∈ s.highLaw.support := by
  obtain ⟨hsub, hvals⟩ := explore_retains
    (secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0)) n s ht
  let ys : ObservedFibre (M := M) s.observed s.high := ⟨y, fun v hv =>
    (highLaw_observation t hy v (hsub hv)).trans (hvals v hv).2⟩
  let _ := s.high_nonempty
  change ys.1 ∈ ((PMF.uniformOfFintype
    (ObservedFibre (M := M) s.observed s.high)).map Subtype.val).support
  exact (PMF.mem_support_map_iff _ _ _).2
    ⟨ys, PMF.mem_support_uniformOfFintype _, rfl⟩

/-- The original outer zero boundary survives both actual explorations. -/
theorem outerBoundary_of_twoSearch_support
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s t : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support)
    (ht : t ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support) :
    OuterBoundaryObserved t := by
  rw [firstSearch, PMF.mem_support_bind_iff] at hs
  obtain ⟨u, hu, hsu⟩ := hs
  obtain ⟨h, _hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  have hfirst := explore_retains
    (nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0)) (E.card + 1)
      (initialState hM hED hD hE h k) hsu
  have hsecond := explore_retains
    (secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0)) n s ht
  intro v hv
  let w : (D : Set Lattice) := ⟨v.1, v.2⟩
  have hi : w ∈ (initialState hM hED hD hE h k).observed :=
    mem_retainedSet_of_boundary hED v hv
  have hw : EvenVertex w.1 := hD v hv
  have hlo : (initialState hM hED hD hE h k).low w = 0 := by
    simp [initialState, height01, hw]
  have hhi : (initialState hM hED hD hE h k).high w = 0 := by
    change highRecord E h w = 0
    rw [highRecord_observed h hi, height_boundary_zero hD h v hv, abs_zero]
  have hsi := hfirst.1 hi
  have hti := hsecond.1 hsi
  exact ⟨hti,
    (hsecond.2 w hsi).1.trans ((hfirst.2 w hi).1.trans hlo),
    (hsecond.2 w hsi).2.trans ((hfirst.2 w hi).2.trans hhi)⟩

/-- If the final high posterior selects the full common cap, the first stopped
search had already selected that cap. Later observations cannot create a new
larger candidate: maximality at the first stop forces equality. -/
theorem possible_first_of_final_cap
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s t : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support)
    (ht : t ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support)
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (y : AmbientSigned (D := (D : Set Lattice)) (M := M))
    (hy : y ∈ t.highLaw.support) :
    possible E hF a root ha (fun _ => True) (fun z => z = 0) s = some E := by
  have hyS : y ∈ s.highLaw.support :=
    highLaw_first_of_second_support hED hF a root ha n s t ht y hy
  have hf := terminal_correct (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t (completionGood (fun z => z = 0) y)
    hstop (highGood_of_completion (fun z => z = 0) t hy)
  rw [hfirst] at hf
  obtain ⟨_hfbd, hfE, _hfmax⟩ := hf
  have hsStop := AdaptiveTerminalClient.firstSearch_stopped hM hED hD hE k E hED hF a root ha
    (fun _ => True) (fun z => z = 0) hs
  have hsO := terminal_correct (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) s (completionGood (fun z => z = 0) y)
    hsStop (highGood_of_completion (fun z => z = 0) s hyS)
  cases hp : possible E hF a root ha (fun _ => True) (fun z => z = 0) s with
  | none =>
      rw [hp] at hsO
      exact (hsO ⟨E, hfE⟩).elim
  | some G =>
      rw [hp] at hsO
      obtain ⟨_hsbd, hsG, hsmax⟩ := hsO
      have hGE : G ⊆ E := hsG.1
      have hEG : E ⊆ G := hsmax E hfE
      have heq : G = E := Finset.Subset.antisymm hGE hEG
      subst G
      rfl

/-- Every old observation at a successful first stopped cap is off its strict
interior. -/
theorem firstSearch_observed_retained
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (s : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support)
    (hcap : possible E hF a root ha (fun _ => True) (fun z => z = 0) s = some E)
    (y : AmbientSigned (D := (D : Set Lattice)) (M := M))
    (hy : y ∈ s.highLaw.support) :
    ∀ v : (D : Set Lattice), v ∈ s.observed →
      Retained (D := D) (E := E) ⟨v.1, v.2⟩ := by
  have hsStop := AdaptiveTerminalClient.firstSearch_stopped hM hED hD hE k E hED hF a root ha
    (fun _ => True) (fun z => z = 0) hs
  have ho := terminal_correct (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) s (completionGood (fun z => z = 0) y)
    hsStop (highGood_of_completion (fun z => z = 0) s hy)
  rw [hcap] at ho
  obtain ⟨_hbd, hEa, _hmax⟩ := ho
  rw [firstSearch, PMF.mem_support_bind_iff] at hs
  obtain ⟨u, hu, hsu⟩ := hs
  obtain ⟨h, _hh, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  intro v hv
  by_cases hold : v ∈ (initialState hM hED hD hE h k).observed
  · exact hold
  · have hmem : v.1 ∈ E := by
      rcases explore_observed_mem_or_mem_cap (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) (E.card + 1)
        (initialState hM hED hD hE h k) hsu v hv with hi | he
      · exact (hold hi).elim
      · exact he
    have hvnew : v.1 ∈ observedIn E s :=
      (mem_observedIn v.2).mpr ⟨hmem, hv⟩
    have hnot : v.1 ∉ observedIn E (initialState hM hED hD hE h k) := by
      intro hm
      exact hold ((mem_observedIn v.2).mp hm).2
    have hprotect := explore_protects_actual_domain (fun _ hv => hED hv)
      hF a root ha (fun _ => True) (fun z => z = 0) (E.card + 1)
      (initialState hM hED hD hE h k) hsu (completionGood (fun z => z = 0) y)
      (highGood_of_completion (fun z => z = 0) s hy) v.1 hvnew hnot
    exact retained_of_not_strictInterior (E := E) (hprotect.2 E hEa)

/-- Every supported successful retained-two-search history has the exact old
observation retention needed by the common-interior posterior identities. -/
theorem retainedTwoSearch_observed_retained
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s t : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support)
    (ht : t ∈ (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).support)
    (hstop : nextSite E (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hsecondStop : secondNextSite (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = none)
    (hfirst : possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E)
    (hsecond : secondPossible (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) t = some E) :
    ∀ v : (D : Set Lattice), v ∈ t.observed →
      Retained (D := D) (E := E) ⟨v.1, v.2⟩ := by
  have hb := outerBoundary_of_twoSearch_support hED hF a root ha hM hD hE k
    n s t hs ht
  let _ : Nonempty (ObservedHeight t.observed t.high) :=
    highObservedNonempty hM hD t hb
  let g : ObservedHeight t.observed t.high := Classical.choice inferInstance
  let y : AmbientSigned (D := (D : Set Lattice)) (M := M) := toAmbient hM g.1
  have hy : y ∈ t.highLaw.support := ambient_mem_highLaw hM t g
  have hp := possible_first_of_final_cap hED hF a root ha hM hD hE k
    n s t hs ht hstop hfirst y hy
  have hyS : y ∈ s.highLaw.support :=
    highLaw_first_of_second_support hED hF a root ha n s t ht y hy
  have hinit := firstSearch_observed_retained hED hF a root ha hM hD hE k
    s hs hp y hyS
  let _ : Nonempty (ObservedHeight t.observed t.low) :=
    lowObservedNonempty hM hD t hb
  let gl : ObservedHeight t.observed t.low := Classical.choice inferInstance
  exact secondOutsideInSearch_retained_of_stopped hED hF a root ha n s t ht
    hsecondStop (ambient_mem_lowLaw hM t gl) hsecond hinit

end RetainedTwoSearchGeometry

section ActualJointLaw

private theorem bind_congr_of_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  apply PMF.ext
  intro b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((p.mem_support_iff a).mpr ha)]

variable {D E : Finset Lattice} {M : ℕ}
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
variable [Fintype (Height01 D)] [Nonempty (Height01 D)]
variable [Fintype (Height01 E)] [Nonempty (Height01 E)]
variable (hED : E ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected E)
variable (a root : Lattice) (ha : a ∉ E)

/-- The literal successful common-cap history, with its original boundary
preservation made explicit for the resampling definition. -/
def successfulCapHistory (t : OrderedObservationState (D : Set Lattice) M) : Prop :=
  possible E hF a root ha (fun _ => True) (fun z => z = 0) t = some E ∧
  secondPossible (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t = some E ∧
  nextSite E (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t = none ∧
  secondNextSite (fun _ hv => hED hv) hF a root ha
    (fun _ => True) (fun z => z = 0) t = none ∧
  bd E ⊆ observedIn E t ∧ OuterBoundaryObserved t

omit [Fintype (Height01 D)] [Nonempty (Height01 D)]
  [Fintype (Height01 E)] [Nonempty (Height01 E)] in
/-- The original charged-sample success predicate together with the automatic
outer-boundary fact is the history predicate above. -/
theorem successfulCapHistory_iff_sample (i : ℕ)
    (t : OrderedObservationState (D : Set Lattice) M)
    (x y : AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    successfulCapHistory hED hF a root ha t ↔
      twoSearchCommonCapSuccess hED hF a root ha i (t, x, y) ∧
        OuterBoundaryObserved t := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
      h.2.2.2.2.2⟩
  · intro h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2⟩

/-- Run the actual retained two-search history. On success use the joint
common-interior kernel; otherwise retain the original posterior pair. -/
def retainedTwoSearchCommonInterior
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    PMF (OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :=
  (firstSearch hM hED hD hE k E hED hF a root ha
    (fun _ => True) (fun z => z = 0)).bind fun s =>
    (secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).bind fun t =>
      if hs : successfulCapHistory hED hF a root ha t then
        (successfulCapAmbientKernel hM hED hD hE hF a root ha t
          hs.2.2.1 hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.2.2.2).map
            (fun q => (t, q.1, q.2))
      else
        (AdaptiveChargedHistoryClient.posteriorPair t).map (fun q => (t, q.1, q.2))

/-- Every supported successful output of the actual resampled law has common
raw height and colour at every point of the common cap. -/
theorem mem_support_retainedTwoSearchCommonInterior_agree
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ)
    {t : OrderedObservationState (D : Set Lattice) M}
    {x y : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hω : (t, x, y) ∈ (retainedTwoSearchCommonInterior hED hF a root ha
      hM hD hE k n).support)
    (hs : successfulCapHistory hED hF a root ha t) :
    (∀ v : E, x.1.1 ⟨v.1, hED v.2⟩ = y.1.1 ⟨v.1, hED v.2⟩) ∧
    (∀ v : E, (x.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
      (y.1.1 ⟨v.1, hED v.2⟩ : ZMod 3)) := by
  rw [retainedTwoSearchCommonInterior, PMF.mem_support_bind_iff] at hω
  obtain ⟨s, hfirst, hω⟩ := hω
  rw [PMF.mem_support_bind_iff] at hω
  obtain ⟨u, hsecond, hω⟩ := hω
  split at hω
  · rename_i hcap
    rw [PMF.mem_support_map_iff] at hω
    obtain ⟨q, hq, heq⟩ := hω
    have hut : u = t := congrArg Prod.fst heq
    subst u
    have hqeq : q = (x, y) := by
      apply Prod.ext
      · exact congrArg (fun z => z.2.1) heq
      · exact congrArg (fun z => z.2.2) heq
    subst q
    exact mem_support_successfulCapAmbientKernel_agree hM hED hD hE hF a root ha
      t hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2 hq
  · rename_i hcap
    rw [PMF.mem_support_map_iff] at hω
    obtain ⟨q, _hq, heq⟩ := hω
    have hut : u = t := congrArg Prod.fst heq
    subst u
    exact (hcap hs).elim

omit [Nonempty (Height01 D)] in
private theorem commonInterior_second_map_history
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (_k : Height01 E)
    (n : ℕ) (s : OrderedObservationState (D : Set Lattice) M) :
    ((secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).bind fun t =>
        if hs : successfulCapHistory hED hF a root ha t then
          (successfulCapAmbientKernel hM hED hD hE hF a root ha t
            hs.2.2.1 hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.2.2.2).map
              (fun q => (t, q.1, q.2))
        else (AdaptiveChargedHistoryClient.posteriorPair t).map
          (fun q => (t, q.1, q.2))).map Prod.fst =
      (secondOutsideInChargedHistory (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) n s).map Prod.fst := by
  rw [secondOutsideInChargedHistory, AdaptiveChargedHistoryClient.chargedHistory_map_history,
    PMF.map_bind]
  have hmap (t : OrderedObservationState (D : Set Lattice) M) :
      (if hs : successfulCapHistory hED hF a root ha t then
        (successfulCapAmbientKernel hM hED hD hE hF a root ha t
          hs.2.2.1 hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.2.2.2).map
            (fun q => (t, q.1, q.2))
      else (AdaptiveChargedHistoryClient.posteriorPair t).map
        (fun q => (t, q.1, q.2))).map Prod.fst = PMF.pure t := by
    split_ifs <;>
      (rw [PMF.map_comp]
       exact PMF.map_const _ _)
  simp_rw [hmap]
  exact PMF.bind_pure _

/-- The resampled law has exactly the original retained terminal-history law. -/
theorem retainedTwoSearchCommonInterior_map_history
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map Prod.fst =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map Prod.fst := by
  simp only [retainedTwoSearchCommonInterior, retainedTwoSearchChargedHistory,
    PMF.map_bind]
  apply bind_congr_of_support
  intro s _hs
  simpa only [PMF.map_bind] using
    commonInterior_second_map_history hED hF a root ha hM hD hE k n s

private theorem commonInterior_second_map_low
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support) :
    ((secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).bind fun t =>
        if hcap : successfulCapHistory hED hF a root ha t then
          (successfulCapAmbientKernel hM hED hD hE hF a root ha t
            hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2).map
              (fun q => (t, q.1, q.2))
        else (AdaptiveChargedHistoryClient.posteriorPair t).map
          (fun q => (t, q.1, q.2))).map (fun z => z.2.1) =
      (secondOutsideInChargedHistory (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) n s).map (fun z => z.2.1) := by
  rw [secondOutsideInChargedHistory, AdaptiveChargedHistoryClient.chargedHistory_map_low,
    PMF.map_bind]
  apply bind_congr_of_support
  intro t ht
  split_ifs with hcap
  · rw [PMF.map_comp]
    have hret := retainedTwoSearch_observed_retained hED hF a root ha hM hD hE k
      n s t hs ht hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1
    exact successfulCapAmbientKernel_fst hM hED hD hE hF a root ha t
      hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2 hret
  · rw [PMF.map_comp]
    exact AdaptiveChargedHistoryClient.posteriorPair_map_fst t

private theorem commonInterior_second_map_high
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s : OrderedObservationState (D : Set Lattice) M)
    (hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support) :
    ((secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).bind fun t =>
        if hcap : successfulCapHistory hED hF a root ha t then
          (successfulCapAmbientKernel hM hED hD hE hF a root ha t
            hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2).map
              (fun q => (t, q.1, q.2))
        else (AdaptiveChargedHistoryClient.posteriorPair t).map
          (fun q => (t, q.1, q.2))).map (fun z => z.2.2) =
      (secondOutsideInChargedHistory (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) n s).map (fun z => z.2.2) := by
  rw [secondOutsideInChargedHistory, AdaptiveChargedHistoryClient.chargedHistory_map_high,
    PMF.map_bind]
  apply bind_congr_of_support
  intro t ht
  split_ifs with hcap
  · rw [PMF.map_comp]
    have hret := retainedTwoSearch_observed_retained hED hF a root ha hM hD hE k
      n s t hs ht hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1
    exact successfulCapAmbientKernel_snd hM hED hD hE hF a root ha t
      hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2 hret
  · rw [PMF.map_comp]
    exact AdaptiveChargedHistoryClient.posteriorPair_map_snd t

/-- The actual resampled low marginal is exactly the original charged low
marginal; this is an equality of laws, not merely of supports. -/
theorem retainedTwoSearchCommonInterior_map_low
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.1) =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map (fun z => z.2.1) := by
  simp only [retainedTwoSearchCommonInterior, retainedTwoSearchChargedHistory,
    PMF.map_bind]
  apply bind_congr_of_support
  intro s hs
  simpa only [PMF.map_bind] using
    commonInterior_second_map_low hED hF a root ha hM hD hE k n s hs

/-- The actual resampled high marginal is exactly the original charged high
marginal. -/
theorem retainedTwoSearchCommonInterior_map_high
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.2) =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map (fun z => z.2.2) := by
  simp only [retainedTwoSearchCommonInterior, retainedTwoSearchChargedHistory,
    PMF.map_bind]
  apply bind_congr_of_support
  intro s hs
  simpa only [PMF.map_bind] using
    commonInterior_second_map_high hED hF a root ha hM hD hE k n s hs

/-- Consequently the two new marginals are precisely the original padded
smaller and larger finite-volume laws. -/
theorem retainedTwoSearchCommonInterior_marginals
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.1) =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        (fun z => z.2.2) =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) := by
  rw [retainedTwoSearchCommonInterior_map_low hED hF a root ha hM hD hE k n,
    retainedTwoSearchCommonInterior_map_high hED hF a root ha hM hD hE k n]
  exact retainedTwoSearchChargedHistory_marginals hM hED hD hE k hED hF a root ha
    (fun _ => True) (fun z => z = 0) n

/-- The complete signed exterior pair read from a retained charged sample. -/
def historyExteriorPair
    {D E : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (z : OrderedObservationState (D : Set Lattice) M ×
      AmbientSigned (D := (D : Set Lattice)) (M := M) ×
      AmbientSigned (D := (D : Set Lattice)) (M := M)) :
    (RetainedVertex D E → ℤ) × (RetainedVertex D E → ℤ) :=
  ((fun v => z.2.1.1.1 v.1), (fun v => z.2.2.1.1 v.1))

private theorem posteriorPair_exterior
    {D E : Finset Lattice} {M : ℕ}
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (t : OrderedObservationState (D : Set Lattice) M) :
    (AdaptiveChargedHistoryClient.posteriorPair t).map
        (fun q => ((fun v : RetainedVertex D E => q.1.1.1 v.1),
          (fun v : RetainedVertex D E => q.2.1.1 v.1))) =
      t.lowLaw.bind fun x => t.highLaw.map fun y =>
        ((fun v : RetainedVertex D E => x.1.1 v.1),
          (fun v : RetainedVertex D E => y.1.1 v.1)) := by
  rw [AdaptiveChargedHistoryClient.posteriorPair, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

private theorem commonInterior_second_map_exterior
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E)
    (n : ℕ) (s : OrderedObservationState (D : Set Lattice) M)
    (_hs : s ∈ (firstSearch hM hED hD hE k E hED hF a root ha
      (fun _ => True) (fun z => z = 0)).support) :
    ((secondOutsideInSearch (fun _ hv => hED hv) hF a root ha
      (fun _ => True) (fun z => z = 0) n s).bind fun t =>
        if hcap : successfulCapHistory hED hF a root ha t then
          (successfulCapAmbientKernel hM hED hD hE hF a root ha t
            hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2).map
              (fun q => (t, q.1, q.2))
        else (AdaptiveChargedHistoryClient.posteriorPair t).map
          (fun q => (t, q.1, q.2))).map (historyExteriorPair (E := E)) =
      (secondOutsideInChargedHistory (fun _ hv => hED hv) hF a root ha
        (fun _ => True) (fun z => z = 0) n s).map (historyExteriorPair (E := E)) := by
  rw [secondOutsideInChargedHistory, AdaptiveChargedHistoryClient.chargedHistory,
    PMF.map_bind, PMF.map_bind]
  apply bind_congr_of_support
  intro t _ht
  split_ifs with hcap
  · rw [PMF.map_comp, PMF.map_comp]
    change (successfulCapAmbientKernel hM hED hD hE hF a root ha t
      hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2).map
        ambientSignedExteriorPair =
      (AdaptiveChargedHistoryClient.posteriorPair t).map ambientSignedExteriorPair
    rw [successfulCapAmbientKernel_exterior hM hED hD hE hF a root ha t
      hcap.2.2.1 hcap.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.2.2.2]
    symm
    change (AdaptiveChargedHistoryClient.posteriorPair t).map
      (fun q => ((fun v : RetainedVertex D E => q.1.1.1 v.1),
        (fun v : RetainedVertex D E => q.2.1.1 v.1))) = _
    exact posteriorPair_exterior t
  · rfl

/-- The whole resampled law has exactly the original joint exterior-pair law.
Per successful history this is the product exterior law proved above. -/
theorem retainedTwoSearchCommonInterior_map_exterior
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).map
        historyExteriorPair =
      (retainedTwoSearchChargedHistory hM hED hD hE k hED hF a root ha
        (fun _ => True) (fun z => z = 0) n).map (historyExteriorPair (E := E)) := by
  simp only [retainedTwoSearchCommonInterior, retainedTwoSearchChargedHistory,
    PMF.map_bind]
  apply bind_congr_of_support
  intro s hs
  simpa only [PMF.map_bind] using
    commonInterior_second_map_exterior hED hF a root ha hM hD hE k n s hs

/-- Client using exactly the pre-existing charged-sample success predicate.
Outer-boundary preservation is inferred from the actual supported history. -/
theorem mem_support_retainedTwoSearchCommonInterior_agree_of_success
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n i : ℕ)
    {t : OrderedObservationState (D : Set Lattice) M}
    {x y : AmbientSigned (D := (D : Set Lattice)) (M := M)}
    (hω : (t, x, y) ∈ (retainedTwoSearchCommonInterior hED hF a root ha
      hM hD hE k n).support)
    (hsuccess : twoSearchCommonCapSuccess hED hF a root ha i (t, x, y)) :
    (∀ v : E, x.1.1 ⟨v.1, hED v.2⟩ = y.1.1 ⟨v.1, hED v.2⟩) ∧
    (∀ v : E, (x.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
      (y.1.1 ⟨v.1, hED v.2⟩ : ZMod 3)) := by
  have hω' := hω
  rw [retainedTwoSearchCommonInterior, PMF.mem_support_bind_iff] at hω'
  obtain ⟨s, hs, hω'⟩ := hω'
  rw [PMF.mem_support_bind_iff] at hω'
  obtain ⟨u, ht, hu⟩ := hω'
  have hut : u = t := by
    split at hu <;>
      (rw [PMF.mem_support_map_iff] at hu
       obtain ⟨q, _hq, heq⟩ := hu
       exact congrArg Prod.fst heq)
  subst u
  have hb := outerBoundary_of_twoSearch_support hED hF a root ha hM hD hE k
    n s t hs ht
  have hcap : successfulCapHistory hED hF a root ha t :=
    (successfulCapHistory_iff_sample hED hF a root ha i t x y).2 ⟨hsuccess, hb⟩
  exact mem_support_retainedTwoSearchCommonInterior_agree hED hF a root ha
    hM hD hE k n hω hcap

/-- Successful disagreement inside the common cap has exactly zero outer
measure under the actual resampled law. -/
theorem retainedTwoSearchCommonInterior_success_disagreement_eq_zero
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) (n i : ℕ) :
    (retainedTwoSearchCommonInterior hED hF a root ha hM hD hE k n).toOuterMeasure
      {ω | twoSearchCommonCapSuccess hED hF a root ha i ω ∧
        ∃ v : E, ω.2.1.1.1 ⟨v.1, hED v.2⟩ ≠
          ω.2.2.1.1 ⟨v.1, hED v.2⟩} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff]
  apply Set.disjoint_left.mpr
  rintro ⟨t, x, y⟩ hω ⟨hs, v, hne⟩
  apply hne
  exact (mem_support_retainedTwoSearchCommonInterior_agree_of_success
    hED hF a root ha hM hD hE k n i hω hs).1 v

end ActualJointLaw

end
end SquareIce.RaySpinka.SuccessfulCapInterior
