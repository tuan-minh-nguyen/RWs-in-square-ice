import SquareIce.RaySpinka.Coupling.IteratedCoupling
import SquareIce.RaySpinka.Coupling.TwoSearchCoupling
import SquareIce.RaySpinka.Exploration.NestedAgreement

set_option warningAsError true

/-!
# Exterior independence for the repeated exploration

After the first signed observation we start the ordered exploration with
the roles of the two heights exchanged. We check independence as in
Ray–Spinka, §4.2, p. 17. We express the agreement event in the two
original heights, before translating any boundary levels.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.IteratedCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding NestedSearch
open MaximalDomainSelectionFibre SignedExteriorInitiation SignedSearchContinuation
open TwoSearchCoupling

variable {D E : Finset Lattice} {a root : Lattice}
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- On every successful first search we have a complete exploration
of the translated first height and the original second height. -/
structure RepeatedLaw (D E : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hE : FiniteSimplyConnected E) (ha : a ∉ E) (root : Lattice)
    extends ExteriorLaw D E hE ha root where
  run : ∀ z ∈ law.support, ∀ G, search root hE ha z.1 = some G →
    ∃ u : Height01 G, Shift z.1 u ∧ ∀ (hG : FiniteSimplyConnected G) (haG : a ∉ G),
      Run root a hG haG u z.2

/-- Both uniform marginals and independence from the exterior hold
for the same joint law through all successive searches. -/
theorem nonempty_repeatedLaw (hED : E ⊆ D) (hD : ExteriorConnected D)
    (hE : FiniteSimplyConnected E) (hExt : ExteriorConnected E) (he : EvenBoundary E)
    (ha : a ∉ D) (root : Lattice) :
    Nonempty (RepeatedLaw D E hE (fun hv => ha (hED hv)) root) := by
  have haE : a ∉ E := fun hv => ha (hED hv)
  let R (G : Finset Lattice) (u : Height01 G) (y : Height01 E) :=
    ∀ (hG : FiniteSimplyConnected G) (haG : a ∉ G), Run root a hG haG u y
  have ordered (G : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)]
      (hGE : G ⊆ E) (hg : EvenBoundary G) (hs : FiniteSimplyConnected G) (haG : a ∉ G) :
      NestedRestart.Coupled (PMF.uniformOfFintype (Height01 G))
        (PMF.uniformOfFintype (Height01 E)) (R G) := by
    obtain ⟨q, hl, hr, hrun⟩ := exists_coupling hGE he hg hs a root haG
    exact ⟨q, hl, hr, fun z hz _ _ => hrun z hz⟩
  obtain ⟨next, h₁, h₂, hrun⟩ := exists_restart hED (Finset.Subset.refl E)
    hE haE root R ordered
  obtain ⟨hl, hr, _⟩ := continuationLaw_marginals hE haE root next h₁ h₂
  obtain ⟨hL, hR, hInd⟩ := continuationLaw_color_marginals hE haE root hD hExt
    a ha haE E (Set.Subset.refl _) next h₁ h₂
  refine ⟨⟨⟨continuationLaw hE haE root next, hl, hr, hL, hR, hInd, ?_⟩, hrun⟩⟩
  rw [continuationLaw_observation hE haE root next h₁ h₂ (fun ρ => ρ.1.1)
    (firstDomain hE haE root) (recorded_domain hE haE root)]
  simp only [independent, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- We test the searches directly on the sampled heights. Whenever they
reach a common domain, the two colourings coincide throughout it. -/
theorem RepeatedLaw.agree {hE : FiniteSimplyConnected E} {ha : a ∉ E}
    (q : RepeatedLaw D E hE ha root) (hED : E ⊆ D)
    {z : Height01 D × Height01 E} (hz : z ∈ q.law.support)
    {G I : Finset Lattice} (hsel : search root hE ha z.1 = some G)
    {hG : FiniteSimplyConnected G} {haG : a ∉ G}
    (m : Meets root a hG haG z.1 z.2 I) :
    ∀ v ∈ I, extendColor D (heightToColor D z.1) v = extendColor E (heightToColor E z.2) v := by
  obtain ⟨u, hu, run⟩ := q.run z hz G hsel
  have hGE := (largestActual_some hE ha hsel).1.1
  have self : Shift z.2 z.2 := by
    refine ⟨0, fun v => ?_⟩
    rw [extendHeight, dif_pos v.2, mul_zero, add_zero]
  have m' := m.shift (hGE.trans hED) hGE (Finset.Subset.refl G) hGE hu self
  intro v hv
  have he := (run hG haG).agree (Finset.Subset.refl G) hGE m' v hv
  rw [extendHeight, dif_pos (m.subset hv)] at he
  rw [← extendHeight_color, ← extendHeight_color]
  exact (hu.colours ⟨v, m.subset hv⟩).trans he

end SquareIce.RaySpinka.IteratedCoupling
