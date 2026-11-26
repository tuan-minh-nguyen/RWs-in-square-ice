import SquareIce.Probability.RaySpinkaSourceSimpleCatalogue
import SquareIce.Probability.RaySpinkaTwoStep

/-!
# The exact positive raw/source-simple outermost bridge

A source-simple raw outermost child covers every raw eligible child and forces
both complete selectors to have its enclosed domain.  This is deliberately a
conditional comparison: no assertion is made that an arbitrary parent has
such a child, nor that a source-simple-only outermost child is raw outermost.
-/

namespace SquareIce.RaySpinka.RawSimpleCover

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.SourceSimpleCatalogue
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Every raw eligible child is enclosed by an actual source-simple eligible
child.  The covering child is allowed to depend on the raw competitor. -/
def RawSourceSimpleCover {h : ℤ × ℤ → ℤ}
    (parent : EssentialLoopDatum h v) : Prop :=
  ∀ γ : LoopGeometry v, EssentialChildGeometry γ parent →
    ∃ δ : LoopGeometry v, SimpleDiagonalChildGeometry δ parent ∧
      γ.enclosed ⊆ δ.enclosed

/-- The generalized maximum-domain equality for the raw complete selector.
Unlike the repository's convenient radius-zero specialization, this form
works at an arbitrary target vertex. -/
theorem genuineOutermost_enclosed_eq_of_rawMaximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {θ γ : LoopGeometry v}
    (hθ : EssentialChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry v, EssentialChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : genuineOutermostEssentialGeometry? parent = some γ) :
    γ.enclosed = θ.enclosed := by
  obtain ⟨ε, hε, hdom⟩ := completeEssentialChildren_domainExhaustive parent θ hθ
  rw [hdom]
  unfold genuineOutermostEssentialGeometry? outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec
      ((essentialChildren (completeEssentialChildren parent) parent).exists_max_image
        (fun δ => δ.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rw [← hdom]
      exact hmax _ (essentialChildGeometry_of_mem_completeEssentialChildren
        (mem_essentialChildren.mp hspec.1).1) hz
    · exact hspec.2 ε hε
  · contradiction

/-- A simple raw-outermost child is exactly the positive bridge hypothesis:
it covers all raw children, and both domain-complete selectors have the same
domain.  The source-simple representative also retains its exact height.
No canonicalization of arbitrary raw lists is asserted. -/
theorem raw_and_sourceSimple_selection_of_simple_rawOutermost
    {h : ℤ × ℤ → ℤ} {parent : EssentialLoopDatum h v} {θ : LoopGeometry v}
    (houter : SourceOutermostChild θ parent) (hs : SimpleDiagonalLoop θ) :
    RawSourceSimpleCover parent ∧
      ∃ γ : LoopGeometry v,
        genuineOutermostEssentialGeometry? parent = some γ ∧
        γ.enclosed = θ.enclosed ∧
        ∃ ε : SourceSimpleEligibleChild parent,
          sourceSimpleOutermostChild? parent = some ε ∧
          ε.1.enclosed = θ.enclosed ∧
          circuitHeight ε.1 h = circuitHeight θ h := by
  have hθ : SimpleDiagonalChildGeometry θ parent := ⟨houter.1, hs⟩
  have hmax : ∀ δ : LoopGeometry v, EssentialChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed := houter.2
  have hmaxs : ∀ δ : LoopGeometry v, SimpleDiagonalChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed := fun δ hδ => hmax δ hδ.1
  have hcover : RawSourceSimpleCover parent := by
    intro γ hγ
    exact ⟨θ, hθ, hmax γ hγ⟩
  cases hraw : genuineOutermostEssentialGeometry? parent with
  | none =>
      exact ((genuineOutermostEssentialGeometry?_none_iff parent).mp hraw
        θ houter.1).elim
  | some γ =>
      have hrawdom : γ.enclosed = θ.enclosed :=
        genuineOutermost_enclosed_eq_of_rawMaximum houter.1 hmax hraw
      cases hsimple : sourceSimpleOutermostChild? parent with
      | none =>
          exact ((sourceSimpleOutermostChild?_none_iff parent).mp hsimple
            θ hθ).elim
      | some ε =>
          exact ⟨hcover, γ, rfl, hrawdom, ε, rfl,
            sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmaxs hsimple,
            sourceSimpleOutermostChild?_height_eq_of_maximum hθ hmaxs hsimple⟩

end
end SquareIce.RaySpinka.RawSimpleCover
