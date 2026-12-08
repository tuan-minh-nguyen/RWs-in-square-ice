import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.RealRadiusCutoffSignEvaluation
import SquareIce.Components.MarkedComponentConditionalExpectation
import SquareIce.TorusLimit.EnvironmentCompact
import SquareIce.Probability.DisjointSignAverages
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Independence.Conditional

/-!
# Conditional independence of planar-radius bands

For any finite collection of sites in each band, we use one finite set of
marked faces. Given the selected spins, disjoint bands depend on disjoint
sets of physical-component signs. Finite-site cylinders generate the
measurable space of each whole field.
-/

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open Components InfiniteVolume ComponentNormalized ComponentConditionalOrthogonality
open CompatibleO1 CompatibleO1.CoherentConsumer CompatibleO1.FullPlaneSignLaw CompatibleO1.E3Integrity

noncomputable section

set_option maxHeartbeats 600000 in
private theorem ae_condProb_inter_finite_sites_on {D : StationaryModel}
    (S : CoherentE3Input D)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, I j ⊆ Set.Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (B : ι → Finset Lattice) (C : ι → Lattice → Set ℝ)
    (hC : ∀ j x, MeasurableSet (C j x)) (s : Finset OddFaceIndex) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A)
    (hgood : ∀ ⦃ω⦄, ω ∈ A → GoodSeeds s ω)
    (hcover : ∀ ⦃ω⦄, ω ∈ A → ∀ j x, x ∈ B j →
      ∀ i, RealRadiusCutoff.ActiveAt (I j) i x ω → i ∈ s) :
    let E (j : ι) := (fun ω x => RealRadiusCutoff.value (I j) (M j) x ω) ⁻¹'
      (B j : Set Lattice).pi (C j)
    ∀ᵐ ω ∂D.π, ω ∈ A → (D.π⟦⋂ j, E j | selectedGeometrySigma⟧) ω =
      (∏ j, D.π⟦E j | selectedGeometrySigma⟧) ω := by
  let E (j : ι) := (fun ω x => RealRadiusCutoff.value (I j) (M j) x ω) ⁻¹'
    (B j : Set Lattice).pi (C j)
  change ∀ᵐ ω ∂D.π, ω ∈ A → (D.π⟦⋂ j, E j | selectedGeometrySigma⟧) ω =
    (∏ j, D.π⟦E j | selectedGeometrySigma⟧) ω
  let F (j : ι) (ω : Environment) (σ : s → Bool) : ℝ :=
    if GoodSeeds s ω then
      if ∀ x ∈ B j, RealRadiusCutoff.markedValue (I j) x ω σ ∈ C j x then 1 else 0
    else 0
  have hE (j : ι) : MeasurableSet (E j) :=
    (MeasurableSet.pi (Finset.countable_toSet _) (fun x _ => hC j x)).preimage
      (measurable_pi_lambda _ fun x => RealRadiusCutoff.measurable_cylinder
        (I j) (RealRadiusCutoff.candidates (M j) x) x)
  have hgeom (j : ι) {ω η : Environment} (h : selectedField ω = selectedField η)
      (σ : s → Bool) : F j ω σ = F j η σ := by
    have hg := goodSeeds_iff_of_selectedField_eq h s
    by_cases hω : GoodSeeds s ω
    · have hη := hg.mp hω
      simp only [F, if_pos hω, if_pos hη,
        RealRadiusCutoff.markedValue_eq_of_selectedField_eq _ _ h hω hη]
    · simp only [F, if_neg hω, if_neg (mt hg.mpr hω)]
  have hm (j : ι) (σ : s → Bool) : Measurable[selectedGeometrySigma] (fun ω => F j ω σ) := by
    refine measurable_of_const_on_selectedField ?_ (fun _ _ h => hgeom j h σ)
    apply Measurable.ite (measurableSet_goodSeeds_fullPlane s) _ measurable_const
    refine Measurable.ite ?_ measurable_const measurable_const
    change MeasurableSet ((fun ω x => RealRadiusCutoff.markedValue (I j) x ω σ) ⁻¹'
      (B j : Set Lattice).pi (C j))
    exact (MeasurableSet.pi (Finset.countable_toSet _) (fun x _ => hC j x)).preimage
      (measurable_pi_lambda _ fun x => RealRadiusCutoff.measurable_markedValue (I j) x σ)
  have hbound (j : ι) (ω : Environment) (σ : s → Bool) : |F j ω σ| ≤ 1 := by
    unfold F
    split_ifs <;> norm_num
  have hagree (j : ι) {ω : Environment} (hω : ω ∈ A) (hs : GoodSeeds s ω) :
      F j ω (actualComponentSigns hs ∘ componentIndex hs) =
        (E j).indicator (fun _ => (1 : ℝ)) ω := by
    have heq : (∀ x ∈ B j, RealRadiusCutoff.markedValue (I j) x ω
          (actualComponentSigns hs ∘ componentIndex hs) ∈ C j x) ↔ ω ∈ E j := by
      change _ ↔ ∀ x ∈ B j, RealRadiusCutoff.value (I j) (M j) x ω ∈ C j x
      refine forall_congr' fun x => forall_congr' fun hx => ?_
      rw [RealRadiusCutoff.markedValue_actual _ _ hs]
      rw [RealRadiusCutoff.cylinder_eq_of_active_subset (I j) (hcover hω j x hx)
        (fun _ => RealRadiusCutoff.mem_candidates_of_active (hI j))]
      rfl
    simp only [F, if_pos hs, heq, Set.indicator]
  have hAfibre {ω η : Environment} (h : selectedField ω = selectedField η) :
      ω ∈ A ↔ η ∈ A := by
    obtain ⟨T, _, hT⟩ := hA
    rw [← hT]
    change selectedField ω ∈ T ↔ selectedField η ∈ T
    rw [h]
  have hcond (G : Environment → (s → Bool) → ℝ) (U : Set Environment)
      (hU : MeasurableSet U)
      (hG : ∀ σ, Measurable[selectedGeometrySigma] (fun ω => G ω σ))
      (hGgeom : ∀ ⦃ω η⦄, selectedField ω = selectedField η → ∀ σ, G ω σ = G η σ)
      (hGbound : ∀ ω σ, |G ω σ| ≤ 1)
      (hreal : ∀ {ω : Environment}, ω ∈ A → ∀ hs : GoodSeeds s ω,
        G ω (actualComponentSigns hs ∘ componentIndex hs) =
          U.indicator (fun _ => (1 : ℝ)) ω) :
      ∀ᵐ ω ∂D.π, ω ∈ A → (D.π⟦U | selectedGeometrySigma⟧) ω =
        if hs : GoodSeeds s ω then
          (𝔼 ε : physicalComponents s hs → Bool, G ω (ε ∘ componentIndex hs)) else 0 := by
    let G' (ω : Environment) (σ : s → Bool) := A.indicator (fun ω => G ω σ) ω
    have hf (σ) : Measurable[selectedGeometrySigma] (fun ω => G' ω σ) :=
      (hG σ).indicator hA
    have hfgeom ⦃ω η : Environment⦄ (h : selectedField ω = selectedField η) (σ) : G' ω σ = G' η σ := by
      by_cases hω : ω ∈ A
      · simp only [G', Set.indicator_of_mem hω, Set.indicator_of_mem ((hAfibre h).mp hω),
          hGgeom h]
      · simp only [G', Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt (hAfibre h).mpr hω)]
    have hfbound (ω σ) : |G' ω σ| ≤ 1 := by
      by_cases hω : ω ∈ A
      · simpa only [G', Set.indicator_of_mem hω] using hGbound ω σ
      · simp [G', Set.indicator_of_notMem hω]
    have hact : (fun ω => if hs : GoodSeeds s ω then
        G' ω (actualComponentSigns hs ∘ componentIndex hs) else 0) =
        A.indicator (U.indicator (fun _ => (1 : ℝ))) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [G', dif_pos (hgood hω), Set.indicator_of_mem hω, hreal hω]
      · simp [G', Set.indicator_of_notMem hω]
    have hint : Integrable (U.indicator (fun _ => (1 : ℝ))) D.π :=
      (integrable_const _).indicator hU
    have hce := ae_condExp_markedObservable S G' 1 hf hfgeom hfbound (by
      rw [hact]
      exact hint.indicator (selectedGeometrySigma_le A hA))
    rw [hact] at hce
    filter_upwards [(condExp_indicator hint hA).symm.trans hce] with ω h hω
    simpa only [G', Set.indicator_of_mem hω, dif_pos (hgood hω)] using h
  have hsingle := ae_all_iff.mpr (fun j => hcond (F j) (E j) (hE j) (hm j)
    (fun _ _ h => hgeom j h) (hbound j) (fun hω hs => hagree j hω hs))
  have hjoint := hcond (fun ω σ => ∏ j, F j ω σ) (⋂ j, E j)
    (MeasurableSet.iInter hE) (fun σ => Finset.measurable_prod _ fun j _ => hm j σ)
    (fun _ _ h σ => Finset.prod_congr rfl fun j _ => hgeom j h σ)
    (fun ω σ => by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hbound j ω σ)).trans_eq
        (Finset.prod_const_one : (∏ _ : ι, (1 : ℝ)) = 1))
    (fun {ω} hω hs => by
      simp_rw [hagree _ hω hs, Set.indicator, Set.mem_iInter]
      simp only [Finset.prod_boole, Finset.mem_univ, true_implies])
  filter_upwards [hsingle, hjoint] with ω hone hall hω
  have hs := hgood hω
  simp only [Finset.prod_apply]
  rw [hall hω, dif_pos hs]
  simp_rw [fun j => hone j hω, dif_pos hs]
  let signs (j : ι) : Set (physicalComponents s hs) := {p |
    ∃ x ∈ B j, ∃ i : s, componentIndex hs i = p ∧ RealRadiusCutoff.ActiveAt (I j) i.1 x ω}
  refine ComponentSigns.expect_prod_of_dependsOn_disjoint signs ?_
    (fun j ε => F j ω (ε ∘ componentIndex hs)) ?_
  · intro j k hjk
    apply Set.disjoint_left.mpr
    rintro p ⟨x, _, i, hi, hai⟩ ⟨y, _, l, hl, hal⟩
    exact RealRadiusCutoff.not_activeAt_of_disjoint_of_componentIndex_eq hs
      (hIJ hjk) (hi.trans hl.symm) hai hal
  · intro j ε τ hετ
    simp only [F, if_pos hs]
    congr 1
    apply propext
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [RealRadiusCutoff.markedValue_eq_of_eq_on_active (I j) x
      (σ := ε ∘ componentIndex hs) (τ := τ ∘ componentIndex hs)
      (fun i hi => hετ (componentIndex hs i) ⟨x, hx, i, rfl, hi⟩)]

private theorem measurableSet_selectedFiniteComponent (i : OddFaceIndex) :
    MeasurableSet[selectedGeometrySigma] {ω | FiniteComponentAt i.1 ω} := by
  let f (ω : Environment) : ℝ := if FiniteComponentAt i.1 ω then 1 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_finiteComponentAt i.1)
    measurable_const measurable_const
  have hfm := measurable_of_const_on_selectedField hf (fun ω η h => by
    simp only [f, finiteComponentAt_iff_of_selectedField_eq h i.1])
  have he : f ⁻¹' {1} = {ω | FiniteComponentAt i.1 ω} := by
    ext ω
    by_cases h : FiniteComponentAt i.1 ω <;> simp [f, h]
  rw [← he]
  exact hfm (measurableSet_singleton 1)

private theorem ae_condProb_inter_finite_sites {D : StationaryModel}
    (S : CoherentE3Input D) {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, I j ⊆ Set.Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (B : ι → Finset Lattice) (C : ι → Lattice → Set ℝ)
    (hC : ∀ j x, MeasurableSet (C j x)) :
    let E (j : ι) := (fun ω x => RealRadiusCutoff.value (I j) (M j) x ω) ⁻¹'
      (B j : Set Lattice).pi (C j)
    D.π⟦⋂ j, E j | selectedGeometrySigma⟧ =ᵐ[D.π]
      ∏ j, D.π⟦E j | selectedGeometrySigma⟧ := by
  let s := Finset.univ.biUnion fun j : ι =>
    (B j).biUnion (RealRadiusCutoff.candidates (M j))
  let A (t : Finset OddFaceIndex) : Set Environment := {ω |
    ∀ i : s, FiniteComponentAt i.1.1 ω ↔ i.1 ∈ t}
  have hm (t : Finset OddFaceIndex) : MeasurableSet[selectedGeometrySigma] (A t) := by
    rw [show A t = ⋂ i : s, {ω | FiniteComponentAt i.1.1 ω ↔ i.1 ∈ t} by
      ext ω
      simp [A]]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i.1 ∈ t
    · simpa only [hi, iff_true] using measurableSet_selectedFiniteComponent i.1
    · rw [show {ω : Environment | FiniteComponentAt i.1.1 ω ↔ i.1 ∈ t} =
          {ω : Environment | FiniteComponentAt i.1.1 ω}ᶜ by
        ext ω
        simp [hi]]
      exact (measurableSet_selectedFiniteComponent i.1).compl
  have hgood (t : s.powerset) ⦃ω⦄ (hω : ω ∈ A t.1) : GoodSeeds t.1 ω := by
    intro i hi
    have his := (Finset.mem_powerset.mp t.2) hi
    exact (hω ⟨i, his⟩).mpr hi
  have hcover (t : s.powerset) ⦃ω⦄ (hω : ω ∈ A t.1)
      (j : ι) (x : Lattice) (hx : x ∈ B j) (i : OddFaceIndex)
      (hi : RealRadiusCutoff.ActiveAt (I j) i x ω) : i ∈ t.1 := by
    have his : i ∈ s := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨x, hx, RealRadiusCutoff.mem_candidates_of_active (hI j) hi⟩⟩
    obtain ⟨hf, _, _⟩ := hi
    exact (hω ⟨i, his⟩).mp hf
  have hall := ae_all_iff.mpr fun t : s.powerset =>
    ae_condProb_inter_finite_sites_on S I M hI hIJ B C hC t.1 (A t.1)
      (hm t.1) (hgood t) (hcover t)
  filter_upwards [hall] with ω hω
  let t := s.filter fun i => FiniteComponentAt i.1 ω
  have ht : t ∈ s.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  exact hω ⟨t, ht⟩ (fun i => by simp [t, i.2])

instance _root_.SquareIce.EnvironmentCompact.environmentPolishSpace : PolishSpace Environment := by
  let _ : MetricSpace Environment := TopologicalSpace.metrizableSpaceMetric Environment
  have : CompleteSpace Environment := complete_of_compact
  infer_instance

/-- For pairwise disjoint bounded sets of planar radii, the whole fields are
jointly independent given the selected even spins. Each `M j` bounds the
sites needed to evaluate the field at any one face. -/
theorem iCondIndepFun_cylinder {D : StationaryModel}
    (S : CoherentE3Input D) {ι : Type*} (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Set.Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k)) :
    iCondIndepFun selectedGeometrySigma selectedGeometrySigma_le
      (fun j ω x => cylinder (I j) (RealRadiusCutoff.candidates (M j) x) x ω) D.π := by
  let J (j : ι) := (fun r : ℝ => r + 2) ⁻¹' I j
  let f (j : ι) (ω : Environment) (x : Lattice) :=
    RealRadiusCutoff.value (J j) (M j) x ω
  have heq (j ω x) : cylinder (I j) (RealRadiusCutoff.candidates (M j) x) x ω =
      f j ω x := cylinder_eq_dual_cylinder _ _ _ _
  simp_rw [heq]
  let C : Set (Set (Lattice → ℝ)) :=
    squareCylinders fun _ => {A : Set ℝ | MeasurableSet A}
  let P (j : ι) : Set (Set Environment) := {A | ∃ T ∈ C, f j ⁻¹' T = A}
  have hC : IsPiSystem C :=
    isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => show MeasurableSet (Set.univ : Set ℝ) from MeasurableSet.univ)
  have hf (j : ι) : Measurable (f j) :=
    measurable_pi_lambda _ fun x =>
      RealRadiusCutoff.measurable_cylinder (J j) (RealRadiusCutoff.candidates (M j) x) x
  have hP (j : ι) (A : Set Environment) (hA : A ∈ P j) : MeasurableSet A := by
    obtain ⟨_, ⟨B, T, hT, rfl⟩, rfl⟩ := hA
    have hTm : ∀ x, MeasurableSet (T x) := Set.mem_univ_pi.mp hT
    exact (MeasurableSet.pi (Finset.countable_toSet B) (fun x _ => hTm x)).preimage (hf j)
  have hgen (j : ι) :
      MeasurableSpace.comap (f j) inferInstance = MeasurableSpace.generateFrom (P j) := by
    have hprod : MeasurableSpace.generateFrom C =
        (inferInstance : MeasurableSpace (Lattice → ℝ)) := generateFrom_squareCylinders
    rw [← hprod, MeasurableSpace.comap_generateFrom]
    rfl
  apply (iCondIndepFun_iff_iCondIndep selectedGeometrySigma selectedGeometrySigma_le
    (fun _ => inferInstance) f D.π).mpr
  refine iCondIndepSets.iCondIndep _ (fun j => (hf j).comap_le) P
    (fun j => hC.comap (f j)) hgen ?_
  apply (iCondIndepSets_iff selectedGeometrySigma selectedGeometrySigma_le P hP D.π).mpr
  intro t E hE
  have hex (j : t) : ∃ B : Finset Lattice, ∃ T : Lattice → Set ℝ,
      (∀ x, MeasurableSet (T x)) ∧ f j ⁻¹' (B : Set Lattice).pi T = E j := by
    obtain ⟨_, ⟨B, T, hT, rfl⟩, he⟩ := hE j j.2
    exact ⟨B, T, Set.mem_univ_pi.mp hT, he⟩
  choose B T hT hET using hex
  have hdisj : Pairwise fun j k : t => Disjoint (J j) (J k) := by
    intro j k hjk
    exact Set.disjoint_left.mpr fun _ hj hk =>
      Set.disjoint_left.mp (hIJ (fun h => hjk (Subtype.ext h))) hj hk
  have h := ae_condProb_inter_finite_sites S (fun j : t => J j) (fun j => M j)
    (fun j => hI j) hdisj B T hT
  change D.π⟦⋂ j : t, f j ⁻¹' (B j : Set Lattice).pi (T j) | selectedGeometrySigma⟧
    =ᵐ[D.π] ∏ j : t, D.π⟦f j ⁻¹' (B j : Set Lattice).pi (T j) | selectedGeometrySigma⟧ at h
  simp_rw [hET] at h
  have hinter : (⋂ j ∈ t, E j) = ⋂ j : t, E j.1 := by
    ext ω
    simp
  rw [hinter, ← Finset.prod_coe_sort]
  exact h

end

end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
