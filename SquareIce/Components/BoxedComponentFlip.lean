import SquareIce.Components.ActualComponentLocality
import SquareIce.Components.EnvironmentFlip
import SquareIce.TorusLimit.PeriodicLocalReplacement
import SquareIce.TorusLimit.ConditionalCylinderMixing
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Fixed-box component flips under the uniform torus laws -/

open Filter MeasureTheory ProbabilityTheory Topology

namespace SquareIce.Components

open InfiniteVolume TorusLimit

noncomputable section

/-- Reverse the component at an odd face when it is finite and contained
in the prescribed box. -/
def boxedComponentFlip (seed : Lattice) (hseed : OddFace seed) (R : ℕ)
    (ω : Environment) : Environment := by
  classical
  exact if h : (complementComponent (normalizedHeight ω) seed).Finite ∧
      ContainedInBox R (complementComponent (normalizedHeight ω) seed) then
    environmentComponentFlip ω hseed h.1 else ω

theorem boxedComponentFlip_involutive (seed : Lattice) (hseed : OddFace seed) (R : ℕ) :
    Function.Involutive (boxedComponentFlip seed hseed R) := by
  classical
  intro ω
  by_cases h : (complementComponent (normalizedHeight ω) seed).Finite ∧
      ContainedInBox R (complementComponent (normalizedHeight ω) seed)
  · have hc := complementComponent_componentFlip (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hseed h.1
    have heq : complementComponent (normalizedHeight (environmentComponentFlip ω hseed h.1)) seed =
        complementComponent (normalizedHeight ω) seed := by
      rw [normalizedHeight_environmentComponentFlip]
      exact hc
    simp only [boxedComponentFlip, dif_pos h]
    split
    next hf =>
      have hC' : (complementComponent (componentFlip (normalizedHeight ω) seed h.1) seed).Finite := by
        rw [hc]
        exact h.1
      exact environmentComponentFlip_environmentComponentFlip ω hseed h.1 hC'
    next hf =>
      exact (hf (by rw [heq]; exact h)).elim
  · simp only [boxedComponentFlip, dif_neg h]

private theorem flip_difference_of_outside {ω : Environment} {seed : Lattice}
    (hseed : OddFace seed) {R : ℕ} {u v : Lattice}
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (hbox : ContainedInBox R (complementComponent (normalizedHeight ω) seed))
    (hu : u ∉ boxFaces R) (hv : v ∉ boxFaces R) (huv : Adjacent u v) :
    normalizedHeight (environmentComponentFlip ω hseed hC) v -
      normalizedHeight (environmentComponentFlip ω hseed hC) u =
      normalizedHeight ω v - normalizedHeight ω u := by
  have hg := componentPotential_gradient (normalizedHeight ω) seed hC huv
  rw [componentForm_eq_zero_of_outside hbox (outsideBox_of_not_mem hu)
    (outsideBox_of_not_mem hv)] at hg
  rw [normalizedHeight_environmentComponentFlip]
  dsimp only [componentFlip]
  linear_combination (-2 * oddSpin (normalizedHeight ω) seed) * hg

private theorem not_mem_boxFaces_of_sub_step {R : ℕ} {x : Lattice}
    (hx : x ∉ boxFaces (R + 1)) (i : Axis) : x - step i ∉ boxFaces R := by
  intro h
  apply hx
  apply mem_boxFaces_succ_of_adjacent h
  have hstep : x - step i + step i = x := sub_add_cancel x (step i)
  fin_cases i
  · exact Or.inr (Or.inl hstep.symm)
  · exact Or.inr (Or.inr (Or.inr hstep.symm))

theorem arrow_boxedComponentFlip_of_not_mem (seed : Lattice) (hseed : OddFace seed)
    (R : ℕ) (ω : Environment) (x : Lattice) (hx : x ∉ boxFaces (R + 1)) (i : Axis) :
    arrow i (boxedComponentFlip seed hseed R ω) x = arrow i ω x := by
  classical
  unfold boxedComponentFlip
  split
  next h =>
    have hxR : x ∉ boxFaces R := by
      intro hm
      apply hx
      simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hm ⊢
      push_cast
      omega
    have h1 : Adjacent (x - (1, 0)) x := Or.inl (sub_add_cancel x (1, 0)).symm
    have h2 : Adjacent (x - (0, 1)) x := Or.inr
      (Or.inr (Or.inl (sub_add_cancel x (0, 1)).symm))
    fin_cases i
    · change (environmentComponentFlip ω hseed h.1).omega1 x = ω.omega1 x
      rw [(normalizedHeight_rep (environmentComponentFlip ω hseed h.1) x).1,
        (normalizedHeight_rep ω x).1]
      exact flip_difference_of_outside hseed h.1 h.2
        (not_mem_boxFaces_of_sub_step hx 1) hxR h2
    · change (environmentComponentFlip ω hseed h.1).omega2 x = ω.omega2 x
      rw [(normalizedHeight_rep (environmentComponentFlip ω hseed h.1) x).2,
        (normalizedHeight_rep ω x).2]
      have heq := flip_difference_of_outside hseed h.1 h.2
        (not_mem_boxFaces_of_sub_step hx 0) hxR h1
      rw [step_zero] at heq
      linear_combination -heq
  next h => rfl

theorem exists_arrowSites_boxedComponentFlip (seed : Lattice) (hseed : OddFace seed) (R : ℕ) :
    ∃ I : Finset Lattice, ∀ ω η : Environment,
      (∀ x ∈ I, ∀ i : Axis, arrow i ω x = arrow i η x) →
      ∀ x ∈ boxFaces (R + 1), ∀ i : Axis,
        arrow i (boxedComponentFlip seed hseed R ω) x =
          arrow i (boxedComponentFlip seed hseed R η) x := by
  classical
  let S := boxFaces (R + 1)
  let J := S ∪ (S.image (· - (1, 0))) ∪ (S.image (· - (0, 1)))
  obtain ⟨I, hI⟩ := exists_arrowSites_for_normalizedHeight J
  refine ⟨I ∪ S, ?_⟩
  intro ω η h x hx i
  have hJ := hI ω η (fun z hz j => h z (Finset.mem_union_left _ hz) j)
  have hS : ∀ z ∈ S, normalizedHeight ω z = normalizedHeight η z :=
    fun z hz => hJ z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  let P (ξ : Environment) := (complementComponent (normalizedHeight ξ) seed).Finite ∧
    ContainedInBox R (complementComponent (normalizedHeight ξ) seed)
  have hlocal {a b : Environment} (hab : ∀ z ∈ S, normalizedHeight a z = normalizedHeight b z)
      (ha : P a) : P b := by
    have hc := complementComponent_eq_of_agree_on_box ha.1 hab ha.2
    change (complementComponent (normalizedHeight b) seed).Finite ∧
      ContainedInBox R (complementComponent (normalizedHeight b) seed)
    rw [hc]
    exact ha
  by_cases hω : P ω
  · have hη := hlocal hS hω
    have hd (z : Lattice) (hz : z ∈ J) :
        normalizedHeight (environmentComponentFlip ω hseed hω.1) z =
          normalizedHeight (environmentComponentFlip η hseed hη.1) z := by
      have hdata := componentData_eq_of_agree_on_box hω.1 hη.1 hS hω.2 z
      have hdata0 := componentData_eq_of_agree_on_box hω.1 hη.1 hS hω.2 0
      rw [normalizedHeight_environmentComponentFlip, normalizedHeight_environmentComponentFlip]
      simp only [componentFlip, hdata.2.1, hdata0.2.1, hdata.2.2.2.2, hJ z hz]
    dsimp only [P] at hω hη
    simp only [boxedComponentFlip, dif_pos hω, dif_pos hη]
    fin_cases i
    · change (environmentComponentFlip ω hseed hω.1).omega1 x =
        (environmentComponentFlip η hseed hη.1).omega1 x
      rw [(normalizedHeight_rep _ x).1, (normalizedHeight_rep _ x).1]
      rw [hd x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
        hd _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
    · change (environmentComponentFlip ω hseed hω.1).omega2 x =
        (environmentComponentFlip η hseed hη.1).omega2 x
      rw [(normalizedHeight_rep _ x).2, (normalizedHeight_rep _ x).2]
      rw [hd x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
        hd _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))]
  · have hη : ¬ P η := fun hη => hω (hlocal (fun z hz => (hS z hz).symm) hη)
    dsimp only [P] at hω hη
    simp only [boxedComponentFlip, dif_neg hω, dif_neg hη]
    exact h x (Finset.mem_union_right _ hx) i

open EnvironmentCompact

/-- A fixed-box component flip is continuous in the arrow-cylinder topology. -/
theorem continuous_boxedComponentFlip (seed : Lattice) (hseed : OddFace seed) (R : ℕ) :
    Continuous (boxedComponentFlip seed hseed R) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  rintro ⟨i, x⟩
  change Continuous (fun ω => bitOfInt (arrow i (boxedComponentFlip seed hseed R ω) x))
  apply (continuous_of_discreteTopology : Continuous bitOfInt).comp
  by_cases hx : x ∈ boxFaces (R + 1)
  · obtain ⟨I, hI⟩ := exists_arrowSites_boxedComponentFlip seed hseed R
    apply continuous_iff_continuousAt.2
    intro ω
    have hnear : ∀ᶠ η in 𝓝 ω, ∀ y ∈ I, ∀ j : Axis, arrow j η y = arrow j ω y := by
      apply (I.eventually_all).2
      intro y _
      have hfixed (j : Axis) : ∀ᶠ η in 𝓝 ω, arrow j η y = arrow j ω y :=
        (continuous_arrow j y).continuousAt.eventually
          ((isOpen_discrete ({arrow j ω y} : Set ℤ)).mem_nhds (Set.mem_singleton _))
      simpa only [Finset.mem_univ, true_implies] using
        ((Finset.univ : Finset Axis).eventually_all).2 (fun j _ => hfixed j)
    exact tendsto_const_nhds.congr' (hnear.mono fun η hη => (hI η ω hη x hx i).symm)
  · simpa only [arrow_boxedComponentFlip_of_not_mem seed hseed R _ x hx i] using continuous_arrow i x

private theorem exists_arrowSites_of_mem_finiteArrowCylinders {C : Set Environment}
    (hC : C ∈ finiteArrowCylinders) :
    ∃ J : Finset Lattice, ∀ ω η : Environment,
      (∀ x ∈ J, ∀ i : Axis, arrow i ω x = arrow i η x) → (ω ∈ C ↔ η ∈ C) := by
  classical
  rcases hC with ⟨D, hD, rfl⟩
  obtain ⟨s, A, _, rfl⟩ := (mem_measurableCylinders D).mp hD
  refine ⟨s.image Prod.snd, fun ω η h => ?_⟩
  have hr : s.restrict (arrowField ω) = s.restrict (arrowField η) := by
    funext q
    exact h q.1.2 (Finset.mem_image_of_mem Prod.snd q.2) q.1.1
  simp only [Set.mem_preimage, mem_cylinder, hr]

private theorem tendsto_measureReal_of_clopen
    {P : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hP : Tendsto P atTop (𝓝 π)) {C : Set Environment} (hC : IsClopen C) :
    Tendsto (fun k => (P k : Measure Environment).real C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP
    (BoundedContinuousFunction.indicator C hC)
  simpa only [BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one hC.1.measurableSet] using h

/-- A fixed-box component flip preserves any common weak limit of the
unrestricted even-square torus laws. -/
theorem measurePreserving_boxedComponentFlip_of_evenTorusLimit
    {π : ProbabilityMeasure Environment} (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (seed : Lattice) (hseed : OddFace seed) (R : ℕ) :
    MeasurePreserving (boxedComponentFlip seed hseed R) (π : Measure Environment) π := by
  let T := boxedComponentFlip seed hseed R
  have hT := continuous_boxedComponentFlip seed hseed R
  refine ⟨hT.measurable, ?_⟩
  change ((π.map hT.measurable.aemeasurable : ProbabilityMeasure Environment) : Measure Environment) =
    (π : Measure Environment)
  apply congrArg ProbabilityMeasure.toMeasure
  apply probabilityMeasure_eq_of_finiteArrowCylinder_eq
  intro C hC
  have hclosed := isClopen_of_mem_finiteArrowCylinders hC
  have hpre := hclosed.preimage hT
  obtain ⟨I, hI⟩ := exists_arrowSites_boxedComponentFlip seed hseed R
  obtain ⟨J, hJ⟩ := exists_arrowSites_of_mem_finiteArrowCylinders hC
  have heq := eventually_finiteVolumeMeasure_preimage_eq_of_localInvolution
    T (boxedComponentFlip_involutive seed hseed R) hT.measurable
    (boxFaces (R + 1)) I J (arrow_boxedComponentFlip_of_not_mem seed hseed R)
    hI hclosed.1.measurableSet hJ
  have hindex : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
  have hraw : Tendsto (fun k => torusProbability (2 * k + 1)) atTop (𝓝 π) :=
    hπ.congr evenTorusProbability_eq_torusProbability
  have hp := tendsto_measureReal_of_clopen hraw hpre
  have ho := tendsto_measureReal_of_clopen hraw hclosed
  have hre : ∀ᶠ k : ℕ in atTop,
      (torusProbability (2 * k + 1) : Measure Environment).real (T ⁻¹' C) =
        (torusProbability (2 * k + 1) : Measure Environment).real C :=
    (hindex.eventually heq).mono fun k hk => congrArg ENNReal.toReal hk
  rw [show ((π.map hT.measurable.aemeasurable : ProbabilityMeasure Environment) :
      Measure Environment) = Measure.map T (π : Measure Environment) from rfl,
    Measure.real_def, Measure.map_apply hT.measurable hclosed.1.measurableSet]
  exact tendsto_nhds_unique hp (ho.congr' (hre.mono fun _ h => h.symm))


open scoped Classical in
/-- The native flip at a given odd seed preserves the unrestricted even-torus
limit. The map reverses the component if it is bounded and is the identity on
the infinite-component branch. -/
theorem measurePreserving_componentFlip_of_evenTorusLimit
    {π : ProbabilityMeasure Environment} (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (seed : Lattice) (hseed : OddFace seed) :
    MeasurePreserving (fun ω : Environment =>
      if hC : (complementComponent (normalizedHeight ω) seed).Finite then
        environmentComponentFlip ω hseed hC else ω) (π : Measure Environment) π := by
  let T := fun ω : Environment =>
    if hC : (complementComponent (normalizedHeight ω) seed).Finite then
      environmentComponentFlip ω hseed hC else ω
  have hagree (ω : Environment) :
      ∀ᶠ R : ℕ in atTop, boxedComponentFlip seed hseed R ω = T ω := by
    by_cases hC : (complementComponent (normalizedHeight ω) seed).Finite
    · filter_upwards [eventually_ge_atTop (finiteCoordinateBound hC)] with R hR
      have hbox : ContainedInBox R (complementComponent (normalizedHeight ω) seed) := by
        intro z hz
        have h := containedInBox_finiteCoordinateBound hC z hz
        have hR' : (finiteCoordinateBound hC : ℤ) ≤ R := by exact_mod_cast hR
        exact ⟨h.1.trans hR', h.2.trans hR'⟩
      have hboth : (complementComponent (normalizedHeight ω) seed).Finite ∧
          ContainedInBox R (complementComponent (normalizedHeight ω) seed) := ⟨hC, hbox⟩
      simp only [boxedComponentFlip, T, dif_pos hC, dif_pos hboth]
    · filter_upwards with R
      have hbox : ¬ ((complementComponent (normalizedHeight ω) seed).Finite ∧
          ContainedInBox R (complementComponent (normalizedHeight ω) seed)) :=
        fun h => hC h.1
      simp only [boxedComponentFlip, T, dif_neg hC, dif_neg hbox]
  have hmeas R := (continuous_boxedComponentFlip seed hseed R).measurable
  have hTm : Measurable T := by
    apply measurable_of_tendsto_metrizable hmeas
    apply tendsto_pi_nhds.2
    intro ω
    exact tendsto_const_nhds.congr' ((hagree ω).mono fun _ h => h.symm)
  refine ⟨hTm, ?_⟩
  ext C hC
  rw [Measure.map_apply hTm hC]
  have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (L := atTop)
    (A := T ⁻¹' C) (π : Measure Environment) (fun R => hmeas R hC)
    (fun ω => (hagree ω).mono fun R hR => by
      simp only [Set.mem_preimage, hR])
  have heq (R : ℕ) : (π : Measure Environment) (boxedComponentFlip seed hseed R ⁻¹' C) =
      (π : Measure Environment) C :=
    (measurePreserving_boxedComponentFlip_of_evenTorusLimit hπ seed hseed R).measure_preimage hC.nullMeasurableSet
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun R => (heq R).symm))

end
end SquareIce.Components
