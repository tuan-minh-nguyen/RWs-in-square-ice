import SquareIce.Probability.RaySpinkaCor42SignWindow
import SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre

set_option warningAsError true

/-!
# The protected domain selected by an annular search

We pass from a certified enclosure to the largest admissible domain in the
search cap. The connected inner set needs to avoid the internal boundary of
the enclosure. The selected domain keeps that set in its strict interior.
-/

namespace SquareIce.RaySpinka

open SquareIce FiniteAlternating MaximalEvenDomain MaximalDomainSelectionFibre

noncomputable section

/-- Filling the component of the target retains a strictly enclosed connected
set and introduces no boundary vertices outside the original boundary. -/
theorem exists_admissible_of_protectedEnclosure {F I : Finset V} {root a : V}
    {h : V → ℤ} {q : ℤ} {P : V → Prop} (γ : CertifiedLevelLoop h root q)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hI : VertexConnected (I : Set V)) (hr : root ∈ I)
    (hprotect : DomainProtects I F γ.enclosed)
    (hboundary : ∀ v ∈ bd γ.enclosed, EvenVertex v ∧ P v) :
    ∃ E, Admissible F root P E ∧ DomainProtects I F E := by
  let U := rootComponent γ.enclosed root
  have hUF : U ⊆ F := fun _ hv => hprotect.2.1 (mem_rootComponent.mp hv).1
  have hIU : I ⊆ U := by
    intro v hv
    have path := hI.2 root hr v hv
    refine mem_rootComponent.mpr ⟨hprotect.1 hv, ?_⟩
    induction path with
    | refl => exact .refl
    | tail _ he ih =>
        exact (ih he.2.1).tail ⟨he.1, hprotect.1 he.2.1, hprotect.1 he.2.2⟩
  let E := fill F U a
  have hUE : U ⊆ E := subset_fill hUF a
  have hEF : E ⊆ F := fill_subset F U a
  have hb : bd E ⊆ bd γ.enclosed := fun _ hv =>
    bd_rootComponent_subset (bd_fill_subset hUF hF.complement ha hv)
  have he : FiniteSimplyConnected E :=
    simplyConnected_fill hUF hF (rootComponent_connected γ.target_mem) ha
  exact ⟨E, ⟨hEF, hUE (hIU hr), he, fun v hv => hboundary v (hb hv)⟩,
    hIU.trans hUE, hEF, Finset.disjoint_left.mpr
      (fun _ hvI hvE => Finset.disjoint_left.mp hprotect.2.2 hvI (hb hvE))⟩

/-- A protected witness in the search cap forces a successful maximal search
and preserves the same connected inner set strictly. -/
theorem largestActual_protects_of_protectedEnclosure {F I : Finset V} {root a : V}
    {h : V → ℤ} {q : ℤ} {P good : V → Prop} (γ : CertifiedLevelLoop h root q)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hI : VertexConnected (I : Set V)) (hr : root ∈ I)
    (hprotect : DomainProtects I F γ.enclosed)
    (hboundary : ∀ v ∈ bd γ.enclosed, EvenVertex v ∧ P v ∧ good v) :
    ∃ G, largestActual hF ha root P good = some G ∧ DomainProtects I F G := by
  obtain ⟨E, hE, hEprotect⟩ :=
    exists_admissible_of_protectedEnclosure γ hF ha hI hr hprotect hboundary
  cases hs : largestActual hF ha root P good with
  | none =>
      have hn := (largestPossible_none_iff hF ha root P good F).mp hs
      exact (hn ⟨E, actual_compatible F hE⟩).elim
  | some G =>
      obtain ⟨hG, hgreatest⟩ := largestActual_some hF ha hs
      have hEG := hgreatest E hE
      refine ⟨G, rfl, hEprotect.1.trans hEG, hG.1, Finset.disjoint_left.mpr ?_⟩
      intro v hvI hvG
      rcases query_preserves_interior hEG hvG with hv | hv
      · exact hv (hEprotect.1 hvI)
      · exact Finset.disjoint_left.mp hEprotect.2.2 hvI hv

/-- The zero search with queries restricted to the annulus succeeds whenever
it has a certified exact-zero witness protecting the inner set. -/
theorem largestActual_zeroProbe_protects {D F I : Finset V} {root a : V} {q : ℤ}
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hFD : F ⊆ D)
    (hI : VertexConnected (I : Set V)) (hr : root ∈ I)
    (h : FiniteHeight.Height01 D)
    (γ : CertifiedLevelLoop (FiniteHeight.extendHeight D h) root q)
    (hprotect : DomainProtects I F γ.enclosed)
    (hboundary : ∀ v ∈ γ.circuit,
      EvenVertex v ∧ FiniteHeight.extendHeight D h v = 0) :
    ∃ G, largestActual hF ha root (fun v => v ∉ I) (heightGood (fun z => z = 0) h) =
        some G ∧ DomainProtects I F G := by
  apply largestActual_protects_of_protectedEnclosure γ hF ha hI hr hprotect
  intro v hv
  obtain ⟨he, hz⟩ := hboundary v (bd_enclosed_subset_circuit γ hv)
  have hvD := hFD (hprotect.2.1 (bd_subset γ.enclosed hv))
  refine ⟨he, fun hvI => Finset.disjoint_left.mp hprotect.2.2 hvI hv, ?_⟩
  rw [FiniteHeight.extendHeight, dif_pos hvD] at hz
  simp only [heightGood, dif_pos hvD, hz, abs_zero]

/-- Two witnesses in consecutive annuli preserve the innermost set when the
second search uses the actual domain selected by the first search. -/
theorem largestActual_two_searches_protect {F J I : Finset V} {root a : V}
    {h k : V → ℤ} {q p : ℤ} {high low : V → Prop}
    (upper : CertifiedLevelLoop h root q) (lower : CertifiedLevelLoop k root p)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hJ : VertexConnected (J : Set V)) (hrJ : root ∈ J)
    (hI : VertexConnected (I : Set V)) (hrI : root ∈ I)
    (hupper : DomainProtects J F upper.enclosed)
    (hlower : DomainProtects I J lower.enclosed)
    (hu : ∀ v ∈ bd upper.enclosed, EvenVertex v ∧ high v)
    (hl : ∀ v ∈ bd lower.enclosed, EvenVertex v ∧ low v) :
    ∃ E G, largestActual hF ha root (fun _ => True) high = some E ∧
      ∃ (hE : FiniteSimplyConnected E) (haE : a ∉ E),
        largestActual hE haE root (fun _ => True) low = some G ∧
          DomainProtects I E G := by
  obtain ⟨E, hEsel, hEprotect⟩ := largestActual_protects_of_protectedEnclosure
    upper hF ha hJ hrJ hupper (P := fun _ => True)
    (fun v hv => ⟨(hu v hv).1, trivial, (hu v hv).2⟩)
  have hE := (largestActual_some hF ha hEsel).1.2.2.1
  have haE : a ∉ E := fun hm => ha (hEprotect.2.1 hm)
  have hIlower : DomainProtects I E lower.enclosed :=
    ⟨hlower.1, hlower.2.1.trans hEprotect.1, hlower.2.2⟩
  obtain ⟨G, hGsel, hGprotect⟩ := largestActual_protects_of_protectedEnclosure
    lower hE haE hI hrI hIlower (P := fun _ => True)
    (fun v hv => ⟨(hl v hv).1, trivial, (hl v hv).2⟩)
  exact ⟨E, G, hEsel, hE, haE, hGsel, hGprotect⟩

end
end SquareIce.RaySpinka
