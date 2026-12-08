import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry
import SquareIce.Probability.RaySpinkaInitialLoopPosterior

set_option maxHeartbeats 800000

/-!
# A genuinely source-simple eligible-child catalogue

Ray--Spinka defines essential level loops as simple `×`-loops with the
specified `±2` height increment (`3color_bernoulli.tex`, Section 4.1, source
lines 556--565).  This module makes that conjunction part of the child type.
Its selector ranges over a finite, domain-exhaustive catalogue of *those*
children only.  It neither changes nor reuses the complete raw-list selector
`genuineOutermostEssentialGeometry?`, and it does not assume that an arbitrary
raw `LoopGeometry` can be canonicalized to a source-simple one.
-/

namespace SquareIce.RaySpinka.SourceSimpleCatalogue

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- An eligible child whose representative is itself a source simple diagonal
loop.  The two proofs are intrinsic to the catalogue element. -/
abbrev SourceSimpleEligibleChild {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :=
  {γ : LoopGeometry v // SimpleDiagonalChildGeometry γ parent}

/-- Source-strength outermostness on precisely the source-simple catalogue.
Compare `InitialLoopPosterior.SourceOutermostChild`, which instead quantifies
over every raw eligible `LoopGeometry` and does not require simplicity. -/
def SourceSimpleOutermostChild {h : ℤ × ℤ → ℤ}
    (δ : LoopGeometry v) (parent : EssentialLoopDatum h v) : Prop :=
  SimpleDiagonalChildGeometry δ parent ∧
    ∀ η : LoopGeometry v, SimpleDiagonalChildGeometry η parent →
      η.enclosed ⊆ δ.enclosed

/-- A raw outermost child becomes a source-simple outermost child as soon as
its own representative is simple.  The reverse implication is not asserted:
the new definition deliberately has a smaller competitor scope. -/
theorem SourceSimpleOutermostChild.ofRaw {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {δ : LoopGeometry v}
    (hδ : SourceOutermostChild δ parent) (hs : SimpleDiagonalLoop δ) :
    SourceSimpleOutermostChild δ parent := by
  exact ⟨⟨hδ.1, hs⟩, fun η hη => hδ.2 η hη.1⟩

/-- Existence of a source-simple eligible representative at a fixed enclosed
domain. -/
def SourceSimpleGeometryAtDomain {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ γ : LoopGeometry v, SimpleDiagonalChildGeometry γ parent ∧ γ.enclosed = D

/-- Choose a source-simple representative at a domain only when one exists.
There is no canonicalization operation on arbitrary raw circuits. -/
noncomputable def sourceSimpleGeometryRepresentative? {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) :
    Option (SourceSimpleEligibleChild parent) :=
  if hD : SourceSimpleGeometryAtDomain parent D then
    some ⟨Classical.choose hD, (Classical.choose_spec hD).1⟩
  else none

lemma sourceSimpleGeometryRepresentative?_domain {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {D : Finset (ℤ × ℤ)}
    {γ : SourceSimpleEligibleChild parent}
    (hγ : sourceSimpleGeometryRepresentative? parent D = some γ) :
    γ.1.enclosed = D := by
  unfold sourceSimpleGeometryRepresentative? at hγ
  split at hγ
  · rename_i hD
    simp only [Option.some.injEq] at hγ
    subst γ
    exact (Classical.choose_spec hD).2
  · contradiction

@[simp] lemma sourceSimpleGeometryRepresentative?_eq_none {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) (D : Finset (ℤ × ℤ)) :
    sourceSimpleGeometryRepresentative? parent D = none ↔
      ¬ SourceSimpleGeometryAtDomain parent D := by
  by_cases hD : SourceSimpleGeometryAtDomain parent D <;>
    simp [sourceSimpleGeometryRepresentative?, hD]

/-- A finite catalogue with one source-simple representative for each realizable
source-simple domain inside the parent. -/
noncomputable def sourceSimpleChildren {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    Finset (SourceSimpleEligibleChild parent) :=
  parent.certificate.enclosed.powerset.biUnion fun D =>
    (sourceSimpleGeometryRepresentative? parent D).toFinset

lemma mem_sourceSimpleChildren {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : SourceSimpleEligibleChild parent} :
    γ ∈ sourceSimpleChildren parent ↔
      ∃ D ⊆ parent.certificate.enclosed,
        sourceSimpleGeometryRepresentative? parent D = some γ := by
  simp [sourceSimpleChildren]

/-- Exact domain exhaustiveness for source-simple children.  Raw eligible
geometries without `SimpleDiagonalLoop` are intentionally not covered. -/
theorem sourceSimpleChildren_domainExhaustive {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) {δ : LoopGeometry v}
    (hδ : SimpleDiagonalChildGeometry δ parent) :
    ∃ γ : SourceSimpleEligibleChild parent, γ ∈ sourceSimpleChildren parent ∧
      δ.enclosed = γ.1.enclosed := by
  have hexist : SourceSimpleGeometryAtDomain parent δ.enclosed := ⟨δ, hδ, rfl⟩
  cases hrep : sourceSimpleGeometryRepresentative? parent δ.enclosed with
  | none =>
      have hnone := (sourceSimpleGeometryRepresentative?_eq_none parent
        δ.enclosed).mp hrep
      exact (hnone hexist).elim
  | some γ =>
      refine ⟨γ, mem_sourceSimpleChildren.mpr ⟨δ.enclosed, hδ.1.1, hrep⟩,
        (sourceSimpleGeometryRepresentative?_domain hrep).symm⟩

private def sourceSimpleDomains {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v) :
    Finset (Finset (ℤ × ℤ)) :=
  parent.certificate.enclosed.powerset.filter (SourceSimpleGeometryAtDomain parent)

private lemma mem_sourceSimpleDomains {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    {D : Finset (ℤ × ℤ)} : D ∈ sourceSimpleDomains parent ↔
      SourceSimpleGeometryAtDomain parent D := by
  rw [sourceSimpleDomains, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun hD => ⟨?_, hD⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := hD
  exact hγ.1.1

private def largestSourceSimpleDomain? (domains : Finset (Finset (ℤ × ℤ))) :
    Option (Finset (ℤ × ℤ)) :=
  if h : domains.Nonempty then some (Classical.choose (domains.exists_max_image Finset.card h))
  else none

private lemma largestSourceSimpleDomain?_spec {domains : Finset (Finset (ℤ × ℤ))}
    {D : Finset (ℤ × ℤ)} (h : largestSourceSimpleDomain? domains = some D) :
    D ∈ domains ∧ ∀ E ∈ domains, E.card ≤ D.card := by
  unfold largestSourceSimpleDomain? at h
  split at h
  · rename_i hne
    cases h
    exact Classical.choose_spec (domains.exists_max_image Finset.card hne)
  · contradiction

/-- First choose an enclosed domain of maximal size, then choose a simple
representative of that domain. The choice of domain depends only on which
domains are available. -/
noncomputable def sourceSimpleOutermostChild? {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    Option (SourceSimpleEligibleChild parent) :=
  (largestSourceSimpleDomain? (sourceSimpleDomains parent)).bind
    (sourceSimpleGeometryRepresentative? parent)

private lemma sourceSimpleOutermostChild?_selectedDomain {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : SourceSimpleEligibleChild parent}
    (hγ : sourceSimpleOutermostChild? parent = some γ) :
    largestSourceSimpleDomain? (sourceSimpleDomains parent) = some γ.1.enclosed := by
  obtain ⟨D, hD, hrep⟩ := Option.bind_eq_some_iff.mp hγ
  rwa [sourceSimpleGeometryRepresentative?_domain hrep]

lemma sourceSimpleOutermostChild?_mem {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {γ : SourceSimpleEligibleChild parent}
    (hγ : sourceSimpleOutermostChild? parent = some γ) :
    γ ∈ sourceSimpleChildren parent := by
  obtain ⟨D, _, hrep⟩ := Option.bind_eq_some_iff.mp hγ
  refine mem_sourceSimpleChildren.mpr ⟨D, ?_, hrep⟩
  rw [← sourceSimpleGeometryRepresentative?_domain hrep]
  exact γ.2.1.1

/-- Equality of the available simple loops preserves the selected domain.
The representatives are permitted to differ. -/
theorem sourceSimpleOutermostChild?_enclosed_eq_of_eligible_iff
    {h h' : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {γ : SourceSimpleEligibleChild parent} {δ : SourceSimpleEligibleChild parent'}
    (heligible : ∀ θ, SimpleDiagonalChildGeometry θ parent ↔ SimpleDiagonalChildGeometry θ parent')
    (hγ : sourceSimpleOutermostChild? parent = some γ)
    (hδ : sourceSimpleOutermostChild? parent' = some δ) :
    δ.1.enclosed = γ.1.enclosed := by
  have hdomains : sourceSimpleDomains parent = sourceSimpleDomains parent' := by
    ext D
    rw [mem_sourceSimpleDomains, mem_sourceSimpleDomains]
    exact exists_congr fun θ => and_congr (heligible θ) Iff.rfl
  have hγD := sourceSimpleOutermostChild?_selectedDomain hγ
  rw [hdomains] at hγD
  exact Option.some.inj ((sourceSimpleOutermostChild?_selectedDomain hδ).symm.trans hγD)

/-- Failure is exactly absence of a source-simple eligible child.  This is
strictly the source-simple stopping rule; the old raw selector instead tests
absence of every raw eligible geometry. -/
theorem sourceSimpleOutermostChild?_none_iff {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) :
    sourceSimpleOutermostChild? parent = none ↔
      ∀ δ : LoopGeometry v, ¬ SimpleDiagonalChildGeometry δ parent := by
  constructor
  · intro hnone δ hδ
    let domains := sourceSimpleDomains parent
    have hne : domains.Nonempty := ⟨δ.enclosed, mem_sourceSimpleDomains.mpr ⟨δ, hδ, rfl⟩⟩
    unfold sourceSimpleOutermostChild? largestSourceSimpleDomain? at hnone
    rw [dif_pos hne] at hnone
    let D := Classical.choose (domains.exists_max_image Finset.card hne)
    have hD : D ∈ domains := (Classical.choose_spec (domains.exists_max_image Finset.card hne)).1
    change sourceSimpleGeometryRepresentative? parent D = none at hnone
    exact ((sourceSimpleGeometryRepresentative?_eq_none parent D).mp hnone)
      (mem_sourceSimpleDomains.mp hD)
  · intro hno
    have hne : ¬ (sourceSimpleDomains parent).Nonempty := by
      rintro ⟨D, hD⟩
      obtain ⟨γ, hγ, _⟩ := mem_sourceSimpleDomains.mp hD
      exact hno γ hγ
    simp [sourceSimpleOutermostChild?, largestSourceSimpleDomain?, hne]

/-- Raw stopping implies source-simple stopping.  No converse or equality of
raw and restricted selected representatives is claimed. -/
theorem sourceSimpleOutermostChild?_none_of_raw_none {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v}
    (hraw : genuineOutermostEssentialGeometry? parent = none) :
    sourceSimpleOutermostChild? parent = none := by
  rw [sourceSimpleOutermostChild?_none_iff]
  intro δ hδ
  exact (genuineOutermostEssentialGeometry?_none_iff parent).mp hraw δ hδ.1

/-- A known source-simple maximum forces the selected representative to have
exactly its domain, including when other representatives tie in cardinality. -/
theorem sourceSimpleOutermostChild?_enclosed_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {θ : LoopGeometry v}
    {γ : SourceSimpleEligibleChild parent}
    (hθ : SimpleDiagonalChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry v, SimpleDiagonalChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : sourceSimpleOutermostChild? parent = some γ) :
    γ.1.enclosed = θ.enclosed := by
  apply Finset.eq_of_subset_of_card_le (hmax _ γ.2)
  exact (largestSourceSimpleDomain?_spec (sourceSimpleOutermostChild?_selectedDomain hγ)).2 _
    (mem_sourceSimpleDomains.mpr ⟨θ, hθ, rfl⟩)

/-- Under a known maximum, the selected subtype value is genuinely outermost
on the source-simple catalogue, not merely a cardinality maximizer. -/
theorem sourceSimpleOutermostChild_of_selection_of_maximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {θ : LoopGeometry v}
    {γ : SourceSimpleEligibleChild parent}
    (hθ : SimpleDiagonalChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry v, SimpleDiagonalChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : sourceSimpleOutermostChild? parent = some γ) :
    SourceSimpleOutermostChild γ.1 parent := by
  have hdom := sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmax hγ
  refine ⟨γ.2, ?_⟩
  intro η hη
  rw [hdom]
  exact hmax η hη

/-- Equal-domain selected representatives retain the exact source circuit
height by the proved simple-diagonal height-uniqueness theorem. -/
theorem sourceSimpleOutermostChild?_height_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {θ : LoopGeometry v}
    {γ : SourceSimpleEligibleChild parent}
    (hθ : SimpleDiagonalChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry v, SimpleDiagonalChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : sourceSimpleOutermostChild? parent = some γ) :
    circuitHeight γ.1 h = circuitHeight θ h := by
  exact simpleDiagonalChildHeightUnique parent γ.1 θ γ.2 hθ
    (sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmax hγ)

/-- A greatest eligible simple domain determines the selected domain and
its level. -/
theorem exists_sourceSimpleSelection_of_outermost {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {δ : LoopGeometry v}
    (hδ : SourceSimpleOutermostChild δ parent) :
    ∃ γ : SourceSimpleEligibleChild parent, sourceSimpleOutermostChild? parent = some γ ∧
      γ.1.enclosed = δ.enclosed ∧ circuitHeight γ.1 h = circuitHeight δ h := by
  cases hnext : sourceSimpleOutermostChild? parent with
  | none => exact ((sourceSimpleOutermostChild?_none_iff parent).mp hnext δ hδ.1).elim
  | some γ => exact ⟨γ, rfl, sourceSimpleOutermostChild?_enclosed_eq_of_maximum hδ.1 hδ.2 hnext,
      sourceSimpleOutermostChild?_height_eq_of_maximum hδ.1 hδ.2 hnext⟩

end
end SquareIce.RaySpinka.SourceSimpleCatalogue
