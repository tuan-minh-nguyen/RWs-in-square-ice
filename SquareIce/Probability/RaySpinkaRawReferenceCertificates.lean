import SquareIce.Probability.RaySpinkaAdaptiveDeepHistory

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Genuine raw reference certificates for deep source histories

This module constructs the reference data left explicit by
`RaySpinkaAdaptiveDeepHistory`.  A selected representative of the genuine raw
catalogue is raw outermost when that catalogue is laminar.  Simplicity is a
separate input: neither cardinality selection nor source-simple selection is
used as a proof of raw outermostness.

Every genuinely stable revealed initial fibre also supplies a reference
observation and an actual one-step history sample.  The initial height/domain
view is identified with `initialSourceCurrent`, and the literal stopped source
recursion survives for one step.  No implication to deeper successors is
asserted unless their own raw certificate inputs are supplied.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.RawReferenceCertificates

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveDeepHistory
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Raw outermostness depends only on the full current height and parent
 domain, together with zero normalization (which both currents possess). -/
theorem sourceOutermostChild_of_currentView_eq {s t : ShiftedCurrent v}
    (hst : currentView s = currentView t) {δ : LoopGeometry v}
    (hout : SourceOutermostChild δ t.root) :
    SourceOutermostChild δ s.root := by
  refine ⟨(essentialChildGeometry_iff_of_currentView_eq hst δ).mpr hout.1, ?_⟩
  intro η hη
  exact hout.2 η ((essentialChildGeometry_iff_of_currentView_eq hst η).mp hη)

/-- An actual representative chosen by the complete raw selector is a genuine
raw outermost reference certificate whenever the complete raw catalogue is
laminar.  This is the source-strength conclusion, not cardinal maximality. -/
theorem sourceOutermostChild_of_genuineSelection {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {δ : LoopGeometry v}
    (hnested : ∀ γ ∈ completeEssentialChildren parent,
      ∀ η ∈ completeEssentialChildren parent,
        γ.enclosed ⊆ η.enclosed ∨ η.enclosed ⊆ γ.enclosed)
    (hselect : genuineOutermostEssentialGeometry? parent = some δ) :
    SourceOutermostChild δ parent := by
  exact ⟨genuineOutermostEssentialGeometry?_eligible hselect,
    fun η hη => genuineOutermostEssentialGeometry?_subset hnested hselect hη⟩

/-- Construct exactly the observation interface consumed by the accepted deep
history package from a genuine raw selection.  The simplicity and strict
anchor inputs remain visible; no canonical simple representative is made from
an arbitrary raw list. -/
def observationOfGenuineSelection (c : InteriorCurrent v) (δ : LoopGeometry v)
    (hnested : ∀ γ ∈ completeEssentialChildren c.current.root,
      ∀ η ∈ completeEssentialChildren c.current.root,
        γ.enclosed ⊆ η.enclosed ∨ η.enclosed ⊆ γ.enclosed)
    (hselect : genuineOutermostEssentialGeometry? c.current.root = some δ)
    (simple : SimpleDiagonalLoop δ) (b : (δ.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ δ.circuit) (anchor_not_mem : c.a.1 ∉ δ.enclosed)
    (strict : ∀ z ∈ c.γ.circuit, z ∉ δ.enclosed) : Observation c where
  δ := δ
  rawOutermost := sourceOutermostChild_of_genuineSelection hnested hselect
  simple := simple
  b := b
  hb := hb
  anchor_not_mem := anchor_not_mem
  strict := strict

@[simp] lemma observationOfGenuineSelection_δ (c : InteriorCurrent v)
    (δ : LoopGeometry v)
    (hnested : ∀ γ ∈ completeEssentialChildren c.current.root,
      ∀ η ∈ completeEssentialChildren c.current.root,
        γ.enclosed ⊆ η.enclosed ∨ η.enclosed ⊆ γ.enclosed)
    (hselect : genuineOutermostEssentialGeometry? c.current.root = some δ)
    (simple : SimpleDiagonalLoop δ) (b : (δ.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ δ.circuit) (anchor_not_mem : c.a.1 ∉ δ.enclosed)
    (strict : ∀ z ∈ c.γ.circuit, z ∉ δ.enclosed) :
    (observationOfGenuineSelection c δ hnested hselect simple b hb
      anchor_not_mem strict).δ = δ := rfl

/-- The repository's native common-envelope hypothesis also upgrades an actual
raw selection to source-strength raw outermostness.  Unlike laminarity, this
permits a disconnected raw envelope; it still says nothing about simplicity
of the selected representative. -/
theorem sourceOutermostChild_of_genuineSelection_of_envelopes
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v} {δ : LoopGeometry v}
    (henvelope : EssentialChildEnvelope parent)
    (hselect : genuineOutermostEssentialGeometry? parent = some δ) :
    SourceOutermostChild δ parent := by
  exact ⟨genuineOutermostEssentialGeometry?_eligible hselect,
    fun η hη => genuineOutermostEssentialGeometry?_subset_of_envelopes
      henvelope hselect hη⟩

/-- Corresponding reference-observation constructor using the actual native
`EssentialChildEnvelope` input. -/
def observationOfGenuineSelectionOfEnvelopes (c : InteriorCurrent v)
    (δ : LoopGeometry v) (henvelope : EssentialChildEnvelope c.current.root)
    (hselect : genuineOutermostEssentialGeometry? c.current.root = some δ)
    (simple : SimpleDiagonalLoop δ) (b : (δ.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ δ.circuit) (anchor_not_mem : c.a.1 ∉ δ.enclosed)
    (strict : ∀ z ∈ c.γ.circuit, z ∉ δ.enclosed) : Observation c where
  δ := δ
  rawOutermost := sourceOutermostChild_of_genuineSelection_of_envelopes
    henvelope hselect
  simple := simple
  b := b
  hb := hb
  anchor_not_mem := anchor_not_mem
  strict := strict

/-- Package an actual zero-boundary interior and its ambient extension as a
finite reference current. -/
def interiorCurrentOfExtension (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h : InteriorExtension γ a 0)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    InteriorCurrent v where
  γ := γ
  a := a
  exterior := extendedHeight γ h
  interior := h
  fintype := inferInstance
  nonempty := inferInstance

/-- The packaged current has precisely the native extended source height. -/
theorem interiorCurrentOfExtension_currentHeight (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (h : InteriorExtension γ a 0)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    (interiorCurrentOfExtension γ a h).current.currentHeight = extendedHeight γ h := by
  funext z
  by_cases hz : z ∈ γ.enclosed
  · exact (interiorCurrentOfExtension γ a h).current_eq_extendedHeight_of_mem hz
  · exact (interiorCurrentOfExtension γ a h).current_apply_of_not_mem hz

/-- The current obtained from a genuine initial source configuration. -/
def interiorCurrentOfInitial (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h : Height01 γ.enclosed)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    InteriorCurrent v :=
  interiorCurrentOfExtension γ a (initialInteriorEquiv γ a ha hγ h)

/-- This is the missing initial height/domain view, stated for the actual
`initialSourceCurrent`, not for a separately chosen representative. -/
theorem currentView_interiorCurrentOfInitial (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h : Height01 γ.enclosed)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    currentView (initialSourceCurrent γ a ha hγ h) =
      currentView (interiorCurrentOfInitial γ a ha hγ h).current := by
  apply CurrentView.ext
  · exact (interiorCurrentOfExtension_currentHeight γ a
      (initialInteriorEquiv γ a ha hγ h)).symm
  · rfl

/-- Convert a real stable revealed-fibre point into a reference observation at
its own source height.  Its stored raw outermost proof is the one carried by
`RevealedOuterLoop`; no pairwise catalogue-nesting premise is needed here. -/
def observationOfRevealedFiber (γ δ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (hγ : InitialBoundaryCircuit γ) (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (simple : SimpleDiagonalLoop δ) (b : (δ.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ δ.circuit) (anchor_not_mem : a.1 ∉ δ.enclosed)
    (strict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    Observation (interiorCurrentOfInitial γ a ha hγ h.1) where
  δ := δ
  rawOutermost := sourceOutermostChild_of_currentView_eq
    (currentView_interiorCurrentOfInitial γ a ha hγ h.1).symm h.2.2.1
  simple := simple
  b := b
  hb := hb
  anchor_not_mem := anchor_not_mem
  strict := strict

/-- The canonical reference point of a one-observation history. -/
def oneStepSelf {c : InteriorCurrent v} (o : Observation c) :
    History.fibre (.cons o (.nil o.advance)) :=
  ⟨c.interior, o.self, rfl, trivial⟩

@[simp] lemma startInterior_oneStepSelf {c : InteriorCurrent v}
    (o : Observation c) :
    History.startInterior (oneStepSelf o) = c.interior := rfl

@[simp] lemma startCurrent_oneStepSelf {c : InteriorCurrent v}
    (o : Observation c) :
    History.startCurrent (oneStepSelf o) = c.current := rfl

/-- The initial source recursion really consumes the supplied reference
observation on its canonical history sample. -/
theorem exists_sourceSimpleNext_view_oneStepSelf {c : InteriorCurrent v}
    (o : Observation c) {s : ShiftedCurrent v}
    (hs : currentView s = currentView c.current) :
    ∃ t : ShiftedCurrent v, sourceSimpleNext? s = some t ∧
      currentView t = currentView (o.nextCurrent o.self) := by
  apply o.exists_sourceSimpleNext_view o.self
  have hself : o.self.1 = c.interior := rfl
  rw [hself]
  change currentView s = currentView c.current
  exact hs

/-- On every actual stable revealed initial fibre, the missing initial view is
proved and the literal stopped recursion has a one-step successor with the
constructed reference successor's complete height and domain. -/
theorem exists_sourceSimpleStoppedIterate_one_revealedFiber
    (γ δ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (hγ : InitialBoundaryCircuit γ)
    (h₀ : Height01 γ.enclosed)
    (hδ : EssentialChildGeometry δ (initialParent γ a ha hγ h₀))
    (simple : SimpleDiagonalLoop δ) (b : (δ.enclosed : Set (ℤ × ℤ)))
    (hb : b.1 ∈ δ.circuit) (anchor_not_mem : a.1 ∉ δ.enclosed)
    (strict : ∀ z ∈ γ.circuit, z ∉ δ.enclosed)
    (h : RevealedFiber γ δ a ha hγ h₀ hδ)
    [Fintype (InteriorExtension γ a 0)] [Nonempty (InteriorExtension γ a 0)] :
    let o := observationOfRevealedFiber γ δ a ha hγ h₀ hδ simple b hb
      anchor_not_mem strict h
    ∃ t : ShiftedCurrent v,
      sourceSimpleStoppedIterate 1 (initialSourceCurrent γ a ha hγ h.1) = some t ∧
        currentView t = currentView (o.nextCurrent o.self) := by
  dsimp only
  have hnext := exists_sourceSimpleNext_view_oneStepSelf
    (observationOfRevealedFiber γ δ a ha hγ h₀ hδ simple b hb
      anchor_not_mem strict h)
    (currentView_interiorCurrentOfInitial γ a ha hγ h.1)
  simpa [sourceSimpleStoppedIterate] using hnext

end
end SquareIce.RaySpinka.RawReferenceCertificates
