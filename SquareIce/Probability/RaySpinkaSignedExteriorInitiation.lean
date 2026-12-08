import SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre
import SquareIce.Probability.RaySpinkaCertifiedEvenDomainClient

/-!
# Signed exterior of the initial exploration

We record the largest even domain with colour-zero boundary inside a finite
cap and the signed height outside its strict interior. Sampling the smaller
height law after this record preserves independence from every exterior
colour. The larger height law is recovered by mixing its exact posteriors.
-/

open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory

namespace SquareIce.RaySpinka.SignedExteriorInitiation

open FiniteAlternating (FiniteSimplyConnected VertexConnected)
open FiniteHeight FiniteColoringModel EvenDomainPadding
open MaximalEvenDomain MaximalDomainSelectionFibre SignedExteriorSplice ExactAbsoluteObservation

noncomputable section

variable {D F E : Finset Lattice} {a : Lattice} [Fintype (Height01 D)]

/-- The finite signed observation, including the entire configuration when
a colour-zero boundary is unavailable. -/
abbrev SignedRecord (hF : FiniteSimplyConnected F) (ha : a ∉ F) (root : Lattice) :=
  ↥((Finset.univ : Finset (Height01 D)).image
    (selectionRecord hF ha root (fun _ => True) (fun z => (6 : ℤ) ∣ z)))

/-- Record the selected domain and its signed exterior before the smaller
height is sampled. -/
def revealSignedExterior (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : Lattice) (h : Height01 D) : SignedRecord (D := D) hF ha root :=
  ⟨selectionRecord hF ha root (fun _ => True) (fun z => (6 : ℤ) ∣ z) h,
    Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩

private theorem revealSignedExterior_surjective (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : Lattice) : Function.Surjective (revealSignedExterior (D := D) hF ha root) := by
  intro ρ
  obtain ⟨h, _, heq⟩ := Finset.mem_image.mp ρ.2
  exact ⟨h, Subtype.ext heq⟩

private def exteriorColors (F : Finset Lattice) (h : Height01 D) :
    {v : D // v.1 ∉ F} → ZMod 3 :=
  fun v => (h.1 v.1 : ZMod 3)

private def recordColors {hF : FiniteSimplyConnected F} {ha : a ∉ F} {root : Lattice}
    (ρ : SignedRecord (D := D) hF ha root) : {v : D // v.1 ∉ F} → ZMod 3 :=
  fun v => (ρ.1.2 v.1 : ZMod 3)

private theorem recordColors_reveal (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (root : Lattice) (h : Height01 D) :
    recordColors (revealSignedExterior hF ha root h) = exteriorColors F h := by
  funext v
  change ((selectionRecord hF ha root (fun _ => True) (fun z => (6 : ℤ) ∣ z) h).2 v.1 :
    ZMod 3) = (h.1 v.1 : ZMod 3)
  unfold selectionRecord
  cases hG : largestActual hF ha root (fun _ => True) (heightGood (fun z => (6 : ℤ) ∣ z) h) with
  | none => rfl
  | some G =>
      have hGF := (largestActual_some hF ha hG).1.1
      have hout : Retained (E := G) v.1 := Or.inl fun hv => v.2 (hGF hv)
      simp only [hout, if_true]

/-- A certified enclosing circuit in the cap forces the signed reveal to
select a domain whose strict interior still contains the protected set. -/
theorem revealSignedExterior_encloses_of_certifiedLoop
    {I : Finset Lattice} {root : Lattice} (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (hFD : F ⊆ D) (h : Height01 D)
    (γ : CertifiedLevelLoop (extendHeight D h) root 6) (hcap : γ.enclosed ⊆ F)
    (hI : VertexConnected (I : Set Lattice)) (hr : root ∈ I) (hin : I ⊆ γ.enclosed)
    (havoid : ∀ v ∈ I, v ∉ γ.circuit)
    (heven : ∀ v ∈ γ.circuit, EvenVertex v) :
    ∃ G, (revealSignedExterior hF ha root h).1.1 = some G ∧
      I ⊆ G ∧ Disjoint I (bd G) := by
  obtain ⟨B, hB, hIB, hbd⟩ := exists_admissible_of_certifiedLoop γ hF ha hcap hI hr hin havoid
    (P := fun v => True ∧ heightGood (fun z => (6 : ℤ) ∣ z) h v) (by
      intro v hv
      have hvD := hFD (hcap (γ.circuit_subset v hv))
      refine ⟨heven v hv, trivial, ?_⟩
      have hlevel := γ.level v hv
      rw [extendHeight, dif_pos hvD] at hlevel
      rw [heightGood, dif_pos hvD]
      exact (dvd_abs _ _).mpr (Int.dvd_of_emod_eq_zero hlevel))
  cases hG : largestActual hF ha root (fun _ => True)
      (heightGood (fun z => (6 : ℤ) ∣ z) h) with
  | none =>
      unfold largestActual at hG
      have hnone := (largestPossible_none_iff hF ha root (fun _ => True)
        (heightGood (fun z => (6 : ℤ) ∣ z) h) F).mp hG
      exact (hnone ⟨B, actual_compatible F hB⟩).elim
  | some G =>
      have hBG := (largestActual_some hF ha hG).2 B hB
      refine ⟨G, ?_, hIB.trans hBG, ?_⟩
      · simp [revealSignedExterior, selectionRecord, hG]
      · rw [Finset.disjoint_left] at hbd ⊢
        intro v hvI hvG
        rcases query_preserves_interior hBG hvG with hv | hv
        · exact hv (hIB hvI)
        · exact hbd hvI hv

variable [Nonempty (Height01 D)] [Fintype (Height01 E)] [Nonempty (Height01 E)]

/-- For a successful exterior reveal the conditional signed height is the
uniform height in the selected even domain, shifted by its revealed level
and spliced into the original exterior. -/
theorem revealSignedExterior_posterior_of_selected
    (hF : FiniteSimplyConnected F) (ha : a ∉ F) (hFD : F ⊆ D)
    (root : Lattice) (h : Height01 D)
    (hE : largestActual hF ha root (fun _ => True)
      (heightGood (fun z => (6 : ℤ) ∣ z) h) = some E) :
    ∃ (hED : E ⊆ D) (he : EvenBoundary E) (H : ℤ) (hH : LevelOnBoundary hED h H),
      H % 6 = 0 ∧
      uniformPosterior (revealSignedExterior hF ha root) (revealSignedExterior hF ha root h) =
        (PMF.uniformOfFintype (Height01 E)).map (fun k => (splice hED he h H hH k).1) := by
  classical
  have hadm := (largestActual_some hF ha hE).1
  have hED : E ⊆ D := hadm.1.trans hFD
  have hb (v : E) (hv : v ∈ internalBoundary E) :
      EvenVertex v.1 ∧ h.1 ⟨v.1, hED v.2⟩ % 6 = 0 := by
    have hbd : v.1 ∈ bd E := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hh := hadm.2.2.2 v.1 hbd
    refine ⟨hh.1, Int.emod_eq_zero_of_dvd ?_⟩
    have hd := hh.2.2
    rw [heightGood, dif_pos (hED v.2)] at hd
    exact (dvd_abs _ _).mp hd
  have he : EvenBoundary E := fun v hv => (hb v hv).1
  obtain ⟨H, h6, hH⟩ := exists_constant_boundary_height_six hadm.2.2.1
    (fun v : E => h.1 ⟨v.1, hED v.2⟩) (fun _ _ hv => h.2.1 _ _ hv) hb ⟨root, hadm.2.1⟩
  have hlevel : LevelOnBoundary hED h H := hH
  refine ⟨hED, he, H, hlevel, h6, ?_⟩
  let obs := revealSignedExterior (D := D) hF ha root
  have hrecord (g : Height01 D) : obs g = obs h ↔
      ∀ v : D, Retained (E := E) v → g.1 v = h.1 v := by
    rw [← selectionRecord_eq_iff hF ha (fun _ => True) (fun z => (6 : ℤ) ∣ z) hE]
    exact Subtype.ext_iff
  let e : {g // obs g = obs h} ≃ ExteriorFibre (E := E) h :=
    Equiv.subtypeEquivRight hrecord
  let e' := (exteriorFibreEquiv hED he h H hlevel).trans e.symm
  let _ : Nonempty {g // obs g = obs h} := ⟨⟨h, rfl⟩⟩
  change uniformPosterior obs (obs h) = _
  rw [uniformPosterior, dif_pos (inferInstance : Nonempty {g // obs g = obs h})]
  calc
    _ = ((PMF.uniformOfFintype (Height01 E)).map e').map Subtype.val := by
      rw [map_uniform_equiv e']
      congr
      exact Subsingleton.elim _ _
    _ = _ := by
      rw [PMF.map_comp]
      rfl

/-- Mix the finite continuation laws against the signed exterior observation. -/
def continuationLaw (hF : FiniteSimplyConnected F) (ha : a ∉ F) (root : Lattice)
    (next : SignedRecord (D := D) hF ha root → PMF (Height01 D × Height01 E)) :
    PMF (Height01 D × Height01 E) :=
  ((PMF.uniformOfFintype (Height01 D)).map (revealSignedExterior hF ha root)).bind next

/-- When the two continuation marginals are the exact larger posterior and the
uniform smaller law, the resulting pair has the original uniform marginals.
Moreover the signed exterior observation and the entire smaller height have
their product law. -/
theorem continuationLaw_marginals (hF : FiniteSimplyConnected F) (ha : a ∉ F) (root : Lattice)
    (next : SignedRecord (D := D) hF ha root → PMF (Height01 D × Height01 E))
    (hfirst : ∀ ρ, (next ρ).map Prod.fst = uniformPosterior (revealSignedExterior hF ha root) ρ)
    (hsecond : ∀ ρ, (next ρ).map Prod.snd = PMF.uniformOfFintype (Height01 E)) :
    (continuationLaw hF ha root next).map Prod.fst = PMF.uniformOfFintype (Height01 D) ∧
    (continuationLaw hF ha root next).map Prod.snd = PMF.uniformOfFintype (Height01 E) ∧
    (continuationLaw hF ha root next).map (fun q => (exteriorColors F q.1, q.2)) =
      ((PMF.uniformOfFintype (Height01 D)).map (exteriorColors F)).bind fun c =>
        (PMF.uniformOfFintype (Height01 E)).map (fun y => (c, y)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp only [continuationLaw, PMF.map_bind, hfirst]
    exact bind_uniformPosterior (revealSignedExterior hF ha root)
  · simp only [continuationLaw, PMF.map_bind, hsecond, PMF.bind_const]
  · let obs := revealSignedExterior (D := D) hF ha root
    have hbranch (ρ : SignedRecord (D := D) hF ha root) :
        (next ρ).map (fun q => (exteriorColors F q.1, q.2)) =
          (PMF.uniformOfFintype (Height01 E)).map (fun y => (recordColors ρ, y)) := by
      rw [← hsecond ρ, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      apply bind_congr_support
      intro q hq
      have hmem : q.1 ∈ (uniformPosterior obs ρ).support := by
        rw [← hfirst ρ, PMF.mem_support_map_iff]
        exact ⟨q, hq, rfl⟩
      have hne : Nonempty {h // obs h = ρ} := by
        obtain ⟨h, hh⟩ := revealSignedExterior_surjective (D := D) hF ha root ρ
        exact ⟨⟨h, hh⟩⟩
      have heq : obs q.1 = ρ := by
        by_contra h
        exact (show uniformPosterior obs ρ q.1 ≠ 0 from hmem)
          ((uniformPosterior_apply obs ρ hne q.1).trans (if_neg h))
      have hc := recordColors_reveal hF ha root q.1
      change recordColors (obs q.1) = exteriorColors F q.1 at hc
      simp only [Function.comp_apply, ← hc, heq]
    simp only [continuationLaw, PMF.map_bind, PMF.bind_map]
    apply congrArg ((PMF.uniformOfFintype (Height01 D)).bind)
    funext h
    exact (hbranch _).trans (by simp only [Function.comp_apply, recordColors_reveal])

end

end SquareIce.RaySpinka.SignedExteriorInitiation
