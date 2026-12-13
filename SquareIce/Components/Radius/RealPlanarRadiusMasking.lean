import SquareIce.Components.Radius.RealPlanarRadiusCutoff
import SquareIce.Components.Heights.ComponentNormalizedGlobalGradient
import SquareIce.Analysis.Contraction.LocalRegularizationMoment

/-!
# Height increments of planar radius cutoffs

We show that each oriented edge difference of a cutoff field is the
original height difference multiplied by the radius test for the
component containing its odd endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory
open scoped BigOperators Classical ENNReal

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open InfiniteVolume Components ComponentNormalized SaturatedActualPhase TorusLimit
open PhaseAugmented Analysis.AugmentedCutoffSpectral Analysis.RealPlanarRadiusSpectral

noncomputable section

private theorem cutoffTerm_eq_if_radius {I : Set ℝ} {ω : Environment} {i : OddFaceIndex}
    (hi : FiniteComponentAt i.1 ω) (x : Lattice) :
    (if RealRadiusCutoff.ActiveAt I i x ω then normalizedSummand i x ω else 0) =
      if dualRadius (normalizedHeight ω) i.1 hi ∈ I then normalizedSummand i x ω else 0 := by
  have hactive : RealRadiusCutoff.ActiveAt I i x ω ↔
      componentPotential (normalizedHeight ω) i.1 hi x ≠ 0 ∧
        dualRadius (normalizedHeight ω) i.1 hi ∈ I := by
    constructor
    · rintro ⟨_, hp, hr⟩
      exact ⟨hp, hr⟩
    · rintro ⟨hp, hr⟩
      exact ⟨hi, hp, hr⟩
  rw [hactive]
  by_cases hp : componentPotential (normalizedHeight ω) i.1 hi x = 0
  · have hz : normalizedSummand i x ω = 0 := by
      simp [normalizedSummand, AEActualBandData.saturatedSummand,
        componentPotentialOrZero_of_finite hi, hp]
    simp [hz]
  · simp [hp]

private theorem latticeRadiusCutoff_sub_eq_masked_height
    (I : Set ℝ) {M : ℕ} (hI : I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    let hC := hf ⟨v, oddFace_of_even_adjacent huv hu⟩
    RealRadiusCutoff.value I M v ω - RealRadiusCutoff.value I M u ω =
      if dualRadius (normalizedHeight ω) v hC ∈ I then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  let hv := oddFace_of_even_adjacent huv hu
  let hC := hf ⟨v, hv⟩
  let t := componentSeeds hv hC
  let s := RealRadiusCutoff.candidates M u ∪ RealRadiusCutoff.candidates M v ∪ t
  have hc (x : Lattice) (hx : RealRadiusCutoff.candidates M x ⊆ s) :
      RealRadiusCutoff.value I M x ω = RealRadiusCutoff.cylinder I s x ω :=
    RealRadiusCutoff.cylinder_eq_of_active_subset I
      (fun _ hi => RealRadiusCutoff.mem_candidates_of_active hI hi)
      (fun _ hi => hx (RealRadiusCutoff.mem_candidates_of_active hI hi))
  have hsv : RealRadiusCutoff.candidates M v ⊆ s :=
    fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have hsu : RealRadiusCutoff.candidates M u ⊆ s :=
    fun _ hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  rw [hc v hsv, hc u hsu]
  unfold RealRadiusCutoff.cylinder
  simp_rw [cutoffTerm_eq_if_radius (hf _)]
  rw [← Finset.sum_sub_distrib]
  let f := fun i : OddFaceIndex =>
    if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then
      normalizedSummand i v ω - normalizedSummand i u ω else 0
  have hs : (∑ i ∈ s, ((if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then
      normalizedSummand i v ω else 0) -
      (if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then normalizedSummand i u ω else 0))) =
      ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    split_ifs <;> simp
  rw [hs]
  have ht : (∑ i ∈ t, f i) = ∑ i ∈ s, f i := by
    apply Finset.sum_subset (fun _ hi => Finset.mem_union_right _ hi)
    intro i _ hi
    have hz : normalizedSummand i v ω - normalizedSummand i u ω = 0 := by
      by_contra hn
      exact hi (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hn)
    simp [f, hz]
  rw [← ht]
  have hr (i : OddFaceIndex) (hi : i ∈ t) :
      dualRadius (normalizedHeight ω) i.1 (hf i) = dualRadius (normalizedHeight ω) v hC :=
    ComponentNormalized.dualRadius_eq_of_mem ((mem_componentSeeds hv hC i).mp hi) (hf i) hC
  change (∑ i ∈ t, f i) = if dualRadius (normalizedHeight ω) v hC ∈ I then _ else _
  by_cases hsel : dualRadius (normalizedHeight ω) v hC ∈ I
  · rw [if_pos hsel, height_sub_eq_globalNormalizedGradient huv hu hC,
      globalNormalizedGradient_eq_componentSeeds huv hu hC]
    unfold normalizedCompleteCylinder
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f, hr i hi, hsel]
  · rw [if_neg hsel]
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, hr i hi, hsel]

/-- The cutoff by the actual planar radius keeps exactly the height increment
on an edge when the component at its odd endpoint has an accepted radius. -/
theorem cylinder_sub_eq_masked_height
    (I : Set ℝ) {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    cylinder I (RealRadiusCutoff.candidates M v) v ω -
        cylinder I (RealRadiusCutoff.candidates M u) u ω =
      if 1 + Metric.diam (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal v))) ∈ I then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  rw [cylinder_eq_dual_cylinder, cylinder_eq_dual_cylinder]
  have hv := oddFace_of_even_adjacent huv hu
  rw [filledPlanarComponent_radius_eq_dualRadius_add_two hv (hf ⟨v, hv⟩)]
  exact latticeRadiusCutoff_sub_eq_masked_height _ hI huv hu hf

/-- Every cutoff height increment has absolute value at most one. -/
theorem abs_cylinder_sub_le_one
    (I : Set ℝ) {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    |cylinder I (RealRadiusCutoff.candidates M v) v ω -
        cylinder I (RealRadiusCutoff.candidates M u) u ω| ≤ 1 := by
  rw [cylinder_sub_eq_masked_height I hI huv hu hf]
  split_ifs
  · exact_mod_cast (normalizedHeight_oneLipschitz ω v u (adjacent_symm huv)).le
  · norm_num

/-- For either checkerboard phase and either orientation of a nearest-neighbour
edge, a single radius determines the increment in every bounded radius set. -/
theorem exists_phaseField_increment_radius
    (σ : PhaseAugmented.Phase) (ω : Environment) {u v : Lattice} (huv : Adjacent u v)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor σ) ω)) :
    ∃ r : ℝ, ∀ (I : Set ℝ) (M : ℕ)
      (hI : (fun t : ℝ => t + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)),
      (phaseField I M hI).toFun σ ω v - (phaseField I M hI).toFun σ ω u =
        if r ∈ I then ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  let z := phaseAnchor σ
  let u' := u - z
  let v' := v - z
  let ω' := translate z ω
  have h' : Adjacent u' v' := by
    simpa only [u', v', sub_eq_add_neg] using ComponentTranslation.adjacent_add (-z) huv
  have hheight (x y : Lattice) :
      normalizedHeight ω' (x - z) - normalizedHeight ω' (y - z) =
        normalizedHeight ω x - normalizedHeight ω y := by
    simp only [ω', SquareIce.normalizedHeight_translate, sub_add_cancel]
    ring
  rcases evenFace_or_oddFace u' with he | ho
  · refine ⟨1 + Metric.diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω'))ᶜ
        (Pick.toReal v'))), fun I M hI => ?_⟩
    rw [phaseField_apply_eq_cylinder, phaseField_apply_eq_cylinder,
      cylinder_sub_eq_masked_height I hI h' he hf, hheight]
  · have he := evenFace_of_odd_adjacent (adjacent_symm h') ho
    refine ⟨1 + Metric.diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω'))ᶜ
        (Pick.toReal u'))), fun I M hI => ?_⟩
    have h := cylinder_sub_eq_masked_height I hI (adjacent_symm h') he hf
    rw [hheight u v] at h
    rw [phaseField_apply_eq_cylinder, phaseField_apply_eq_cylinder]
    change _ = if _ ∈ I then _ else 0 at h
    split_ifs at h ⊢ with hr <;> push_cast at h ⊢ <;> linarith only [h]

/-- The continuous circuit tail gives finiteness of the odd-face component
at each seed. -/
theorem ae_finiteComponentAt_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height) (i : OddFaceIndex) :
    ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω := by
  filter_upwards [UnpinnedDKKLM.ae_isBounded_planarComponent_of_source S i.1] with ω hω
  exact finite_complementComponent_of_isBounded_planar i.2 hω

/-- Outside the range of radii bounded by the protective circuit, the
added planar-radius cutoff is constant throughout the inner lattice box. -/
theorem cylinder_Ioc_eq_of_mem_protectiveEvent
    {ω : Environment} {a x : Lattice} {q M : ℕ} {R L L' : ℝ}
    (hG : ω ∈ protectiveEvent a (q : ℝ) R) (hR : 0 ≤ R)
    (hL : 1 + 2 * R ≤ L) (hx : x ∈ centeredFaceBox a q)
    (hI : (fun r : ℝ => r + 2) ⁻¹' Ioc L L' ⊆ Iic ((M : ℝ) + 1))
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    cylinder (Ioc L L') (RealRadiusCutoff.candidates M x) x ω =
      cylinder (Ioc L L') (RealRadiusCutoff.candidates M a) a ω := by
  refine eq_of_mem_protectiveEvent_of_masked_increment (L' := L') hG hR hL hx
    (fun v => cylinder (Ioc L L') (RealRadiusCutoff.candidates M v) v ω) ?_
  intro v w hvw hv
  have h := cylinder_sub_eq_masked_height (Ioc L L') hI hvw hv hf
  split_ifs at h ⊢ <;> exact h

/-- The almost-sure finiteness statement in the translated checkerboard phase. -/
theorem ae_forall_finiteComponentAt_phase (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ b ∂law D, ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1) := by
  have hmeas : MeasurableSet {b : PhaseAugmented.Ω | ∀ i : OddFaceIndex,
      FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1)} := by
    have hs (σ : Phase) : MeasurableSet {ω : Environment | ∀ i : OddFaceIndex,
        FiniteComponentAt i.1 (translate (phaseAnchor σ) ω)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_finiteComponentAt i.1).preimage (measurable_translate (phaseAnchor σ))
    have he : {b : PhaseAugmented.Ω | ∀ i : OddFaceIndex,
        FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1)} =
        ⋃ σ : Phase, {ω : Environment | ∀ i : OddFaceIndex,
          FiniteComponentAt i.1 (translate (phaseAnchor σ) ω)} ×ˢ {σ} := by
      ext b
      simp
    rw [he]
    exact MeasurableSet.iUnion fun σ => (hs σ).prod (measurableSet_singleton _)
  apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
  have h (σ : Phase) : ∀ᵐ ω ∂D.π, ∀ i : OddFaceIndex,
      FiniteComponentAt i.1 (translate (phaseAnchor σ) ω) :=
    (D.stationary (phaseAnchor σ)).quasiMeasurePreserving.tendsto_ae.eventually (ae_all_iff.2 hf)
  filter_upwards [h 0, h 1] with ω hzero hone
  exact ae_of_all _ fun σ => by
    rcases phase_anchor_eq_zero_or_one σ with hσ | hσ
    · simpa only [hσ] using hzero
    · simpa only [hσ] using hone

/-- On a protected box, every face value of the interval cutoff agrees
with its value at the centre. -/
theorem phaseField_const_on_phaseProtectiveEvent
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    {a : Lattice} {q M : ℕ} {R L L' : ℝ} (hR : 0 ≤ R) (hL : 1 + 2 * R ≤ L)
    (hI : (fun r : ℝ => r + 2) ⁻¹' Ioc L L' ⊆ Iic ((M : ℝ) + 1)) :
    ∀ᵐ b ∂law D, b ∈ phaseProtectiveEvent a (q : ℝ) R →
      ∀ x ∈ centeredFaceBox a q,
        (phaseField (Ioc L L') M hI).toFun b.2 b.1 x =
          (phaseField (Ioc L L') M hI).toFun b.2 b.1 a := by
  filter_upwards [ae_forall_finiteComponentAt_phase D (ae_finiteComponentAt_of_source S)]
    with b hf
  intro hb x hx
  rw [phaseField_apply_eq_cylinder, phaseField_apply_eq_cylinder]
  have hx' : x - phaseAnchor b.2 ∈ centeredFaceBox (a - phaseAnchor b.2) q := by
    rw [mem_centeredFaceBox] at hx ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at hx ⊢
    omega
  exact cylinder_Ioc_eq_of_mem_protectiveEvent hb hR hL hx' hI hf

/-- The planar radius increment is constant throughout a protected box on
the phase-augmented law, with the corresponding failure probability. -/
theorem planarObservable_const_on_phaseProtectiveEvent
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    {a : Lattice} {q M : ℕ} {R L L' : ℝ}
    (hq : 4 ≤ (q : ℝ)) (hqR : (q : ℝ) ≤ R / 2) (hL : 1 + 2 * R ≤ L)
    (hI : (fun r : ℝ => r + 2) ⁻¹' Ioc L L' ⊆ Iic ((M : ℝ) + 1)) :
    law D (phaseProtectiveEvent a (q : ℝ) R)ᶜ ≤
      ENNReal.ofReal (2 * ((q : ℝ) / R) ^ S.beta) ∧
    ∀ x ∈ centeredFaceBox a q, ∀ᵐ b ∂law D,
      b ∈ phaseProtectiveEvent a (q : ℝ) R →
      (translateLp D 2 x (planarObservable D (Ioc L L') M hI)) b =
        (translateLp D 2 a (planarObservable D (Ioc L L') M hI)) b := by
  refine ⟨measure_phaseProtectiveEvent_compl_le_of_source S a hq hqR, ?_⟩
  intro x hx
  let F := phaseField (Ioc L L') M hI
  filter_upwards [translateLp_fieldObservable D F x, translateLp_fieldObservable D F a,
    phaseField_const_on_phaseProtectiveEvent S (by linarith : 0 ≤ R) hL hI] with b hxb hab hconst
  intro hb
  change (translateLp D 2 x (fieldObservable D F)) b =
    (translateLp D 2 a (fieldObservable D F)) b
  rw [hxb, hab, hconst hb x hx]

/-- The oscillation around the centre on any finite subset of the box is
controlled by the maximum over those same faces and the failure probability. -/
theorem integral_planarCutoffOscillation_pow_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    {q M : ℕ} {R L L' : ℝ}
    (hq : 4 ≤ (q : ℝ)) (hqR : (q : ℝ) ≤ R / 2) (hL : 1 + 2 * R ≤ L)
    (hI : (fun r : ℝ => r + 2) ⁻¹' Ioc L L' ⊆ Iic ((M : ℝ) + 1))
    {ι : Type*} [Fintype ι] (x : ι → Lattice) (i₀ : ι)
    (hx : ∀ i, x i ∈ centeredFaceBox (x i₀) q)
    (p : ℕ) (hp : 0 < p) :
    let ψ (b : PhaseAugmented.Ω) (x : Lattice) := (phaseField (Ioc L L') M hI).toFun b.2 b.1 x
    (∫ b, ‖fun i => ψ b (x i) - ψ b (x i₀)‖ ^ p ∂law D) ≤
      2 ^ p * Real.sqrt (∫ b, ‖fun i => ψ b (x i)‖ ^ (2 * p) ∂law D) *
        Real.sqrt (2 * ((q : ℝ) / R) ^ S.beta) := by
  let F := phaseField (Ioc L L') M hI
  let a := x i₀
  let X (b : PhaseAugmented.Ω) : ι → ℝ := fun i => F.toFun b.2 b.1 (x i)
  let Y (b : PhaseAugmented.Ω) : ι → ℝ := fun i => X b i - X b i₀
  let G := phaseProtectiveEvent a (q : ℝ) R
  have hR0 : 0 < R := by linarith
  have hmeas (x : Lattice) : Measurable (fun b : PhaseAugmented.Ω => F.toFun b.2 b.1 x) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact F.measurable_toFun σ x
  have hXmeas : Measurable X := measurable_pi_lambda _ fun i => hmeas (x i)
  have hYmeas : Measurable Y := measurable_pi_lambda _ fun i => (hmeas (x i)).sub (hmeas a)
  have hXbound (b : PhaseAugmented.Ω) : ‖X b‖ ≤ F.bound := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (F.norm_le b.2 b.1 a))).2
    exact fun i => F.norm_le b.2 b.1 (x i)
  have hYbound (b : PhaseAugmented.Ω) : ‖Y b‖ ≤ 2 * ‖X b‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖X b i - X b i₀‖ ≤ _
    exact (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (norm_le_pi_norm (X b) i) (norm_le_pi_norm (X b) i₀))
  have hXlp : MemLp X ((2 * p : ℕ) : ℝ≥0∞) (law D) :=
    MemLp.of_bound hXmeas.aestronglyMeasurable F.bound (ae_of_all _ hXbound)
  have hYlp : MemLp Y ((2 * p : ℕ) : ℝ≥0∞) (law D) :=
    MemLp.of_bound hYmeas.aestronglyMeasurable (2 * F.bound) (ae_of_all _ fun b =>
      (hYbound b).trans (mul_le_mul_of_nonneg_left (hXbound b) (by norm_num)))
  have hzero : ∀ᵐ b ∂law D, b ∈ G → Y b = 0 := by
    filter_upwards [phaseField_const_on_phaseProtectiveEvent S hR0.le hL hI]
      with b hb
    intro hG
    funext i
    exact sub_eq_zero.mpr (hb hG (x i) (hx i))
  have hmoment := Analysis.integral_norm_pow_le_of_zero_on p hp hYlp
    (measurableSet_phaseProtectiveEvent a (q : ℝ) R) hzero
  have htop : (∫ b, ‖Y b‖ ^ (2 * p) ∂law D) ≤
      (2 : ℝ) ^ (2 * p) * ∫ b, ‖X b‖ ^ (2 * p) ∂law D := by
    rw [← integral_const_mul]
    refine integral_mono hYlp.integrable_norm_pow' (hXlp.integrable_norm_pow'.const_mul _) ?_
    intro b
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hYbound b) (2 * p)
  have hprob : (law D).real Gᶜ ≤ 2 * ((q : ℝ) / R) ^ S.beta := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (measure_phaseProtectiveEvent_compl_le_of_source S a hq hqR)
    rwa [ENNReal.toReal_ofReal (by positivity)] at ht
  calc
    _ ≤ Real.sqrt ((2 : ℝ) ^ (2 * p) * ∫ b, ‖X b‖ ^ (2 * p) ∂law D) *
        Real.sqrt (2 * ((q : ℝ) / R) ^ S.beta) :=
      hmoment.trans (mul_le_mul (Real.sqrt_le_sqrt htop) (Real.sqrt_le_sqrt hprob)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by
      have he : (2 : ℝ) ^ (2 * p) = ((2 : ℝ) ^ p) ^ 2 := by rw [mul_comm 2 p, pow_mul]
      rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ p)]

/-- A cutoff at any bounded set of planar radii has unit nearest-neighbour
increments in the stationary Hilbert space. -/
theorem norm_translateLp_sub_planarObservable_le_one
    (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {z : Lattice} (hz : Adjacent 0 z) :
    ‖translateLp D 2 z (planarObservable D I M hI) - planarObservable D I M hI‖ ≤ 1 := by
  refine Analysis.norm_translateLp_sub_le_one_of_masked_height D I
    (fun ω x => cylinder I (RealRadiusCutoff.candidates M x) x ω)
    (planarObservable D I M hI) (translateLp_planarObservable D hI) ?_ hz
  filter_upwards [ae_forall_finiteComponentAt_phase D hf] with b hfb
  exact fun {_ _} hvw hv => cylinder_sub_eq_masked_height I hI hvw hv hfb

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
