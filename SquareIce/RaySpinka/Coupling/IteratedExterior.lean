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
open TwoSearchCoupling NestedHistory ExactAbsoluteObservation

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
  restarts : RestartLaw root a E (law.map (fun z => tail (stage root hE ha z.1 z.2)))

/-- Both uniform marginals and independence from the exterior hold
for the same joint law through all successive searches. -/
theorem nonempty_repeatedLaw (hED : E ⊆ D) (hD : ExteriorConnected D)
    (hE : FiniteSimplyConnected E) (hExt : ExteriorConnected E) (he : EvenBoundary E)
    (ha : a ∉ D) (root : Lattice) :
    Nonempty (RepeatedLaw D E hE (fun hv => ha (hED hv)) root) := by
  have haE : a ∉ E := fun hv => ha (hED hv)
  let R (G : Finset Lattice) (u : Height01 G) (y : Height01 E) :=
    ∀ (hG : FiniteSimplyConnected G) (haG : a ∉ G), Run root a hG haG u y
  let K (G : Finset Lattice) (p : PMF (Height01 D × Height01 E)) :=
    ∀ (hG : FiniteSimplyConnected G) (haG : a ∉ G),
      RestartLaw root a E (p.map (path root hG haG))
  have ordered (G : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)]
      (hGE : G ⊆ E) (hg : EvenBoundary G) (hs : FiniteSimplyConnected G) (haG : a ∉ G) :
      ∃ q : PMF (Height01 G × Height01 E),
        q.map Prod.fst = PMF.uniformOfFintype (Height01 G) ∧
        q.map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
        (∀ z ∈ q.support, R G z.1 z.2) ∧
        ∀ restore : Height01 G → Height01 D, G ⊆ D →
          (∀ u, Shift (restore u) u) → K G (q.map (fun z => (restore z.1, z.2))) := by
    obtain ⟨q, hl, hr, hrun, ht⟩ := exists_coupling hGE he hg hs a root haG
    refine ⟨q, hl, hr, fun z hz _ _ => hrun z hz, ?_⟩
    intro restore hGD shift hG haG'
    rw [PMF.map_comp, Function.comp_def, map_eq (g := path root hG haG') q (fun z _ =>
      path_shift hGD hGE (Finset.Subset.refl G) hGE (shift z.1) (self_shift z.2))]
    exact .pair hGE (Finset.Subset.refl E) hg he hE q hl hr hrun ht
  obtain ⟨next, h₁, h₂, hK, hrun⟩ := exists_restart hED (Finset.Subset.refl E)
    hE haE root R K ordered
  have restarts : RestartLaw root a E ((continuationLaw hE haE root next).map
      (fun z => tail (stage root hE haE z.1 z.2))) := by
    apply RestartLaw.average
    intro ρ hρ
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hρ
    have hsel (z) (hz : z ∈ (next (revealSignedExterior hE haE root x)).support) :
        search root hE haE z.1 = search root hE haE x := by
      let obs := revealSignedExterior (D := D) hE haE root
      have hmem : z.1 ∈ (uniformPosterior obs (obs x)).support := by
        rw [← h₁, PMF.mem_support_map_iff]
        exact ⟨z, hz, rfl⟩
      rw [uniformPosterior, dif_pos (show Nonempty {g // obs g = obs x} from ⟨⟨x,rfl⟩⟩)] at hmem
      obtain ⟨g, _, hg⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      have hx : obs z.1 = obs x := hg ▸ g.2
      exact (recorded_domain hE haE root z.1).symm.trans
        ((congrArg (fun v => v.1.1) hx).trans (recorded_domain hE haE root x))
    cases h : search root hE haE x with
    | none =>
      refine RestartLaw.constant (w := fun _ => (.failed : Stage a)) ?_ .failed
      intro z hz
      unfold tail
      rw [stage_after_first, select_of_none ((hsel z hz).trans h), walk_failed]
    | some G =>
      have adm := (largestActual_some hE haE h).1
      have haG : a ∉ G := fun hv => haE (adm.1 hv)
      refine Eq.mpr (congrArg (RestartLaw root a E) ?_)
        (hK _ G ((recorded_domain hE haE root x).trans h) adm.2.2.1 haG)
      apply map_eq
      intro z hz
      unfold tail
      rw [stage_after_first, select_of_some adm.2.2.1 haG ((hsel z hz).trans h)]
      rfl
  obtain ⟨hl, hr, _⟩ := continuationLaw_marginals hE haE root next h₁ h₂
  obtain ⟨hL, hR, hInd⟩ := continuationLaw_color_marginals hE haE root hD hExt
    a ha haE E (Set.Subset.refl _) next h₁ h₂
  refine ⟨⟨⟨continuationLaw hE haE root next, hl, hr, hL, hR, hInd, ?_⟩, hrun, restarts⟩⟩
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
  have m' := m.shift (hGE.trans hED) hGE (Finset.Subset.refl G) hGE hu (self_shift z.2)
  intro v hv
  have he := (run hG haG).agree (Finset.Subset.refl G) hGE m' v hv
  rw [extendHeight, dif_pos (m.subset hv)] at he
  rw [← extendHeight_color, ← extendHeight_color]
  exact (hu.colours ⟨v, m.subset hv⟩).trans he

end SquareIce.RaySpinka.IteratedCoupling
