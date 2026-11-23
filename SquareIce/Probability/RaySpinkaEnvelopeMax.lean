import SquareIce.Probability.RaySpinkaOutermostScale

/-!
# Envelope maximality without a laminar-family hypothesis

This is a fresh proof on the square-ice `LoopGeometry.enclosed` carrier.  It
adapts the finite envelope argument inspected in PottsContinuity-lean at commit
`f458b1980a1a41ef5d7febc670fd16bdaadb48bf`, file
`PottsContinuity/Exploration/FiniteEnvelopeMaxSelector.lean`.  No declaration
or compiled artifact from that later-toolchain package is imported.
-/

namespace SquareIce.RaySpinka

noncomputable section

variable {v : ℤ × ℤ}

/-- The existing finite outermost selector contains every eligible candidate
when every two candidates in the finite family have a candidate containing
both enclosed domains.  Pairwise nesting is not required. -/
theorem outermostEssentialGeometry?_subset_of_envelopes
    {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v}
    (henvelope : ∀ γ ∈ essentialChildren G parent,
      ∀ δ ∈ essentialChildren G parent,
        ∃ ε ∈ essentialChildren G parent,
          γ.enclosed ∪ δ.enclosed ⊆ ε.enclosed)
    {γ δ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ)
    (hδ : δ ∈ essentialChildren G parent) :
    δ.enclosed ⊆ γ.enclosed := by
  classical
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec
      ((essentialChildren G parent).exists_max_image
        (fun ε => ε.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    by_contra hnot
    obtain ⟨ε, hε, hcontain⟩ := henvelope _ hspec.1 _ hδ
    have hstrict :
        (Classical.choose ((essentialChildren G parent).exists_max_image
          (fun η => η.enclosed.card) hC)).enclosed ⊂
        (Classical.choose ((essentialChildren G parent).exists_max_image
          (fun η => η.enclosed.card) hC)).enclosed ∪ δ.enclosed := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_union_left, ?_⟩
      intro heq
      apply hnot
      rw [heq]
      exact Finset.subset_union_right
    have hlt := Finset.card_lt_card hstrict
    have hle := Finset.card_le_card hcontain
    have hmax := hspec.2 ε hε
    omega
  · contradiction

/-- On the domain-complete catalogue, an envelope for arbitrary eligible
certified geometries suffices for source-strength outermost containment.
Unlike `genuineOutermostEssentialGeometry?_subset`, no laminar-family premise
is needed.  The envelope itself is an explicit geometric input; this theorem
does not construct one. -/
theorem genuineOutermostEssentialGeometry?_subset_of_envelopes
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v}
    (henvelope : ∀ γ δ : LoopGeometry v,
      EssentialChildGeometry γ parent → EssentialChildGeometry δ parent →
        ∃ ε : LoopGeometry v, EssentialChildGeometry ε parent ∧
          γ.enclosed ∪ δ.enclosed ⊆ ε.enclosed)
    {γ δ : LoopGeometry v}
    (hγ : genuineOutermostEssentialGeometry? parent = some γ)
    (hδ : EssentialChildGeometry δ parent) :
    δ.enclosed ⊆ γ.enclosed := by
  obtain ⟨δ', hδ'mem, hδ'domain⟩ :=
    completeEssentialChildren_domainExhaustive parent δ hδ
  have hsub : δ'.enclosed ⊆ γ.enclosed := by
    refine outermostEssentialGeometry?_subset_of_envelopes
      (G := completeEssentialChildren parent) (parent := parent) ?_ hγ hδ'mem
    intro η hη ζ hζ
    have hηeligible := (mem_essentialChildren.mp hη).2
    have hζeligible := (mem_essentialChildren.mp hζ).2
    obtain ⟨θ, hθeligible, hθcontain⟩ :=
      henvelope η ζ hηeligible hζeligible
    obtain ⟨θ', hθ'mem, hθ'domain⟩ :=
      completeEssentialChildren_domainExhaustive parent θ hθeligible
    exact ⟨θ', hθ'mem, by simpa only [← hθ'domain] using hθcontain⟩
  rw [hδ'domain]
  exact hsub

-- Compatibility: the former pairwise-nesting hypothesis is a special case.
example {h : ℤ × ℤ → ℤ} {G : Finset (LoopGeometry v)}
    {parent : EssentialLoopDatum h v}
    (hnested : ∀ γ ∈ G, ∀ δ ∈ G,
      γ.enclosed ⊆ δ.enclosed ∨ δ.enclosed ⊆ γ.enclosed)
    {γ δ : LoopGeometry v}
    (hγ : outermostEssentialGeometry? G parent = some γ)
    (hδ : δ ∈ essentialChildren G parent) :
    δ.enclosed ⊆ γ.enclosed := by
  apply outermostEssentialGeometry?_subset_of_envelopes ?_ hγ hδ
  intro η hη ζ hζ
  have hηG := (mem_essentialChildren.mp hη).1
  have hζG := (mem_essentialChildren.mp hζ).1
  rcases hnested η hηG ζ hζG with hle | hge
  · refine ⟨ζ, hζ, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxη | hxζ
    · exact hle hxη
    · exact hxζ
  · refine ⟨η, hη, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hxη | hxζ
    · exact hxη
    · exact hge hxζ

#check @outermostEssentialGeometry?_subset_of_envelopes
#check @genuineOutermostEssentialGeometry?_subset_of_envelopes
#print axioms SquareIce.RaySpinka.outermostEssentialGeometry?_subset_of_envelopes
#print axioms SquareIce.RaySpinka.genuineOutermostEssentialGeometry?_subset_of_envelopes

end

end SquareIce.RaySpinka
