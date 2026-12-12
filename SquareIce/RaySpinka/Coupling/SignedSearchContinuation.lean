import SquareIce.RaySpinka.Coupling.SignedExteriorInitiation
import SquareIce.RaySpinka.Exploration.NestedSearch

set_option warningAsError true

/-!
# Ordered search after the signed exterior observation

We condition on the signed exterior of the first domain and translate its
boundary level to zero. We couple this interior with the second height,
then restore the boundary level and the signed exterior.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SignedSearchContinuation
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding
open MaximalEvenDomain MaximalDomainSelectionFibre SignedExteriorSplice ExactAbsoluteObservation
open SignedExteriorInitiation

variable {D E F : Finset Lattice} {a : Lattice} [Fintype (Height01 D)]

lemma recorded_domain (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : Lattice) (h : Height01 D) :
    (revealSignedExterior hF ha root h).1.1 =
      largestActual hF ha root (fun _ => True) (heightGood (fun z => (6 : ℤ) ∣ z) h) := by
  change (selectionRecord hF ha root (fun _ => True) (fun z => (6 : ℤ) ∣ z) h).1 = _
  unfold selectionRecord
  cases largestActual hF ha root (fun _ => True) (heightGood (fun z => (6 : ℤ) ∣ z) h) <;> rfl

variable [Nonempty (Height01 D)] [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- We condition on the signed exterior as in Ray–Spinka, §4.2, Step 1.
On a selected domain we recover the first height from the new sample
by adding a multiple of six. We retain the relation on the new samples. -/
theorem exists_restart (hFD : F ⊆ D) (hFE : F ⊆ E)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (root : Lattice)
    (R : ∀ G : Finset Lattice, Height01 G → Height01 E → Prop)
    (K : Finset Lattice → PMF (Height01 D × Height01 E) → Prop)
    (ordered : ∀ (G : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)],
      G ⊆ E → EvenBoundary G → FiniteSimplyConnected G → a ∉ G →
        ∃ q : PMF (Height01 G × Height01 E),
          q.map Prod.fst = PMF.uniformOfFintype (Height01 G) ∧
          q.map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
          (∀ z ∈ q.support, R G z.1 z.2) ∧
          ∀ restore : Height01 G → Height01 D, G ⊆ D →
            (∀ u, NestedSearch.Shift (restore u) u) →
            K G (q.map (fun z => (restore z.1, z.2)))) :
    ∃ next : SignedRecord (D := D) hF ha root → PMF (Height01 D × Height01 E),
      (∀ ρ, (next ρ).map Prod.fst = uniformPosterior (revealSignedExterior hF ha root) ρ) ∧
      (∀ ρ, (next ρ).map Prod.snd = PMF.uniformOfFintype (Height01 E)) ∧
      (∀ ρ G, ρ.1.1 = some G → K G (next ρ)) ∧
      ∀ z ∈ (continuationLaw hF ha root next).support, ∀ G,
        NestedSearch.search root hF ha z.1 = some G →
          ∃ u : Height01 G, NestedSearch.Shift z.1 u ∧ R G u z.2 := by
  classical
  let obs := revealSignedExterior (D := D) hF ha root
  have branch (ρ : SignedRecord (D := D) hF ha root) :
      ∃ p : PMF (Height01 D × Height01 E),
        p.map Prod.fst = uniformPosterior obs ρ ∧
        p.map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
        (∀ G, ρ.1.1 = some G → K G p) ∧
        ∀ z ∈ p.support, ∀ G, ρ.1.1 = some G →
          ∃ u : Height01 G, NestedSearch.Shift z.1 u ∧ R G u z.2 := by
    obtain ⟨h, _, heq⟩ := Finset.mem_image.mp ρ.2
    have hr : revealSignedExterior hF ha root h = ρ := Subtype.ext heq
    subst ρ
    rw [recorded_domain]
    cases hs : largestActual hF ha root (fun _ => True)
        (heightGood (fun r => (6 : ℤ) ∣ r) h) with
    | none =>
      let μ := uniformPosterior obs (obs h)
      let ν := PMF.uniformOfFintype (Height01 E)
      refine ⟨μ.bind (fun x => ν.map (fun y => (x, y))), ?_, ?_, by simp⟩
      · rw [PMF.map_bind]
        refine Eq.trans ?_ (PMF.bind_pure μ)
        apply congrArg (PMF.bind μ)
        funext x
        rw [PMF.map_comp]
        exact PMF.map_const ν x
      · rw [PMF.map_bind]
        refine Eq.trans ?_ (PMF.bind_const μ ν)
        apply congrArg (PMF.bind μ)
        funext x
        rw [PMF.map_comp]
        exact PMF.map_id ν
    | some G =>
      have hadm := (largestActual_some hF ha hs).1
      have haG : a ∉ G := fun hm => ha (hadm.1 hm)
      let _ : Fintype (Height01 G) := FiniteHeight.height01Fintype G a haG
      let _ : Nonempty (Height01 G) :=
        ⟨⟨fun v => height01 v.1, fun v w hvw =>
          (isHeight_iff_adjacent height01).mp height01_isHeight v.1 w.1 hvw, fun _ _ => rfl⟩⟩
      obtain ⟨hGD, hG, L, hL, h6, hpost⟩ :=
        revealSignedExterior_posterior_of_selected hF ha hFD root h hs
      obtain ⟨q, hq₁, hq₂, hR, hK⟩ :=
        ordered G (hadm.1.trans hFE) hG hadm.2.2.1 haG
      let restore (k : Height01 G) := (splice hGD hG h L hL k).1
      have shift (u : Height01 G) : NestedSearch.Shift (restore u) u := by
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h6
        subst L
        exact NestedSearch.shift_splice hGD hG h k hL u
      refine ⟨q.map (fun z => (restore z.1, z.2)), ?_, ?_, ?_, ?_⟩
      · rw [PMF.map_comp]
        change q.map (restore ∘ Prod.fst) = _
        rw [← PMF.map_comp, hq₁]
        exact hpost.symm
      · rw [PMF.map_comp]
        exact hq₂
      · intro G' hG'
        cases Option.some.inj hG'
        exact hK restore hGD shift
      · intro z hz G' hG'
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        have heqG := Option.some.inj hG'
        subst G'
        exact ⟨u.1, shift u.1, hR u hu⟩
  choose next hfirst hsecond hK hagree using branch
  refine ⟨next, hfirst, hsecond, hK, ?_⟩
  intro z hz G hG
  obtain ⟨ρ, hρ, hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨h, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hρ
  have hmem : z.1 ∈ (uniformPosterior obs ρ).support := by
    rw [← hfirst ρ, PMF.mem_support_map_iff]
    exact ⟨z, hnext, rfl⟩
  have hne : Nonempty {g // obs g = ρ} := ⟨⟨h,hr⟩⟩
  rw [uniformPosterior, dif_pos hne] at hmem
  obtain ⟨g, _, hg⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have heq : revealSignedExterior hF ha root z.1 = ρ := hg ▸ g.2
  apply hagree ρ z hnext G
  rw [← heq, recorded_domain]
  exact hG

/-- For each signed record we preserve the conditional first law and the
uniform second law. Whenever the second height has a zero-boundary domain
inside the selected domain, the two colours agree throughout that domain. -/
theorem exists_continuation (hFD : F ⊆ D) (hFE : F ⊆ E)
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (root : Lattice)
    (ordered : ∀ (G : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)],
      ∀ hGE : G ⊆ E, EvenBoundary G → FiniteSimplyConnected G → a ∉ G →
        ∃ q : PMF (Height01 G × Height01 E),
          q.map Prod.fst = PMF.uniformOfFintype (Height01 G) ∧
          q.map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
          ∀ z ∈ q.support, ∀ H, MaximalEvenDomain.Admissible G root
            (fun v => True ∧ heightGood (fun r => r = 0) z.2 v) H →
            ∀ v : G, v.1 ∈ H → (z.1.1 v : ZMod 3) = (z.2.1 ⟨v.1,hGE v.2⟩ : ZMod 3)) :
    ∃ next : SignedRecord (D := D) hF ha root → PMF (Height01 D × Height01 E),
      (∀ ρ, (next ρ).map Prod.fst = uniformPosterior (revealSignedExterior hF ha root) ρ) ∧
      (∀ ρ, (next ρ).map Prod.snd = PMF.uniformOfFintype (Height01 E)) ∧
      ∀ z ∈ (continuationLaw hF ha root next).support, ∀ G,
        largestActual hF ha root (fun _ => True)
          (heightGood (fun r => (6 : ℤ) ∣ r) z.1) = some G →
        ∀ H, MaximalEvenDomain.Admissible G root
          (fun v => True ∧ heightGood (fun r => r = 0) z.2 v) H →
          ∀ (v : Lattice) (hd : v ∈ D) (he : v ∈ E), v ∈ H →
            (z.1.1 ⟨v,hd⟩ : ZMod 3) = (z.2.1 ⟨v,he⟩ : ZMod 3) := by
  let R (G : Finset Lattice) (u : Height01 G) (y : Height01 E) :=
    ∀ H, MaximalEvenDomain.Admissible G root
      (fun v => True ∧ heightGood (fun r => r = 0) y v) H →
      ∀ (v : G) (he : v.1 ∈ E), v.1 ∈ H → (u.1 v : ZMod 3) = (y.1 ⟨v.1,he⟩ : ZMod 3)
  have step (G : Finset Lattice) [Fintype (Height01 G)] [Nonempty (Height01 G)]
      (hGE : G ⊆ E) (he : EvenBoundary G) (hG : FiniteSimplyConnected G) (haG : a ∉ G) :
      ∃ q : PMF (Height01 G × Height01 E),
        q.map Prod.fst = PMF.uniformOfFintype (Height01 G) ∧
        q.map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
        ∀ z ∈ q.support, R G z.1 z.2 := by
    obtain ⟨q, hl, hr, hagree⟩ := ordered G hGE he hG haG
    exact ⟨q, hl, hr, fun z hz H hH v _ hv => hagree z hz H hH v hv⟩
  obtain ⟨next, hl, hr, _, hs⟩ := exists_restart hFD hFE hF ha root R (fun _ _ => True)
    (fun G _ _ hGE he hG haG => by
      obtain ⟨q, hl, hr, hs⟩ := step G hGE he hG haG
      exact ⟨q, hl, hr, hs, fun _ _ _ => trivial⟩)
  refine ⟨next, hl, hr, ?_⟩
  intro z hz G hG H hH v hd he hv
  obtain ⟨u, shift, hagree⟩ := hs z hz G hG
  have hcol := shift.colours ⟨v, hH.1 hv⟩
  rw [extendHeight, dif_pos hd] at hcol
  exact hcol.trans (hagree H hH ⟨v, hH.1 hv⟩ he hv)

end SquareIce.RaySpinka.SignedSearchContinuation
