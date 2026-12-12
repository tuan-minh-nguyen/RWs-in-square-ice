import SquareIce.RaySpinka.Exploration.AdaptiveTerminalClient
import SquareIce.RaySpinka.Coupling.SignedExteriorSplice

set_option warningAsError true

/-! Boundary observations and the unobserved interior after the first ordered search. -/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.FirstSearchProtection
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.AdaptiveTerminalClient
open SquareIce.RaySpinka.SignedExteriorSplice

variable {D E : Finset Lattice} {M : ℕ}
    (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop)
    {t : OrderedObservationState (D : Set Lattice) M}

/-- Throughout the first search both recorded heights vanish on the outer boundary. -/
theorem firstSearch_outer_boundary
    (ht : t ∈ (firstSearch hM hED hD hE k F hFD hF a root ha P
      (fun z => z = 0)).support) :
    ∀ v ∈ internalBoundary D, (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) ∈ t.observed ∧
      t.low ⟨v.1,v.2⟩ = 0 ∧ t.high ⟨v.1,v.2⟩ = 0 := by
  rw [firstSearch] at ht
  obtain ⟨s, hs, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨h, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  subst s
  obtain ⟨hobs, hvals⟩ := explore_retains _ _ _ hst
  intro v hv
  have hb := mem_retainedSet_of_boundary hED v hv
  obtain ⟨hl, hh⟩ := hvals _ hb
  refine ⟨hobs hb, hl.trans ?_, hh.trans ?_⟩
  · change height01 v.1 = 0
    simp [height01, hD v hv]
  · exact (highRecord_observed h hb).trans (by rw [height_boundary_zero hD h v hv, abs_zero])

/-- When the search is confined to the smaller domain, every observation lies
outside the strict interior of the selected even domain. -/
theorem firstSearch_protection (hFE : F ⊆ E)
    (ht : t ∈ (firstSearch hM hED hD hE k F hFD hF a root ha P
      (fun z => z = 0)).support)
    {G : Finset V}
    (hG : possible F hF a root ha P (fun z => z = 0) t = some G) :
    G ⊆ F ∧ EvenBoundary G ∧
      (∀ v : D, (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) ∈ t.observed → Retained (E := G) v) := by
  have hstop := firstSearch_stopped hM hED hD hE k F hFD hF a root ha P
    (fun z => z = 0) ht
  have hcorrect := terminal_correct (fun _ hv => hFD hv) hF a root ha P
    (fun z => z = 0) t (highGood (fun z => z = 0) t) hstop (fun _ _ => Iff.rfl)
  rw [hG] at hcorrect
  obtain ⟨_, hadm, _⟩ := hcorrect
  refine ⟨hadm.1, ?_, ?_⟩
  · intro v hv
    exact (hadm.2.2.2 v.1 (Finset.mem_image.mpr ⟨v,hv,rfl⟩)).1
  rw [firstSearch] at ht
  obtain ⟨s, hs, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨h, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  subst s
  have hprotect := explore_protects_actual_domain (fun _ hv => hFD hv) hF a root ha P
    (fun z => z = 0) _ _ hst (highGood (fun z => z = 0) t) (fun _ _ => Iff.rfl)
  intro v hv
  by_cases hg : v.1 ∈ G
  · refine Or.inr ⟨hg, ?_⟩
    have hf := hadm.1 hg
    by_cases hb : (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) ∈ retainedSet D E
    · rcases hb with hn | ⟨he, he'⟩
      · exact (hn (hFE hf)).elim
      · exact boundary_restrict (hadm.1.trans hFE) ⟨v.1, he⟩ he' hg
    have hm := (mem_observedIn (F := F) (s := t) v.2).mpr ⟨hf,hv⟩
    have hbd := ((hprotect v.1 hm (fun hx => hb ((mem_observedIn v.2).mp hx).2)).2
      G hadm).resolve_left (not_not.mpr hg)
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hbd
    exact (show w = (⟨v.1,hg⟩ : G) from Subtype.ext heq) ▸ hw
  · exact Or.inl hg

end SquareIce.RaySpinka.FirstSearchProtection
