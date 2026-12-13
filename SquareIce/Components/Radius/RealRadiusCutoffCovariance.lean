import SquareIce.Components.Radius.RealPlanarRadiusCutoff
import SquareIce.Components.Radius.RealRadiusCutoffSignEvaluation
import SquareIce.Components.Signs.SelectedSpinMeasurability
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Covariance of fields selected by their actual component radius

Using the coherent conditional sign law, each contribution to covariance
comes from one physical component present at both faces. We obtain zero
covariance for disjoint radius sets and beyond the upper radius bound.
-/

open scoped BigOperators ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume
open ComponentNormalized SaturatedActualPhase ComponentConditionalOrthogonality
open CompatibleO1
open CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer CompatibleO1.E3Integrity
open CompatibleO1.FullPlaneSignLaw
open PhaseAugmented

noncomputable section

private def withSigns (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (ε : physicalComponents s hgood → Bool) : ℝ :=
  markedValue I x ω (fun i => ε (componentIndex hgood i))

private lemma withSigns_actual (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) :
    withSigns I x hgood (actualComponentSigns hgood) = cylinder I s x ω :=
  markedValue_actual I x hgood

private lemma abs_withSigns_le {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (ε : physicalComponents s hgood → Bool) :
    |withSigns I x hgood ε| ≤ (s.card : ℝ) * ((M : ℝ) + 1) := by
  unfold withSigns markedValue
  calc
    |∑ i : s, markedCoefficient I i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))|
      ≤ ∑ i : s, |markedCoefficient I i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : s, ((M : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [abs_mul, ComponentSigns.spin_abs, mul_one]
      unfold markedCoefficient
      split_ifs with hi
      · obtain ⟨hC, _hp, hr⟩ := hi
        have hm : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) := by
          exact_mod_cast componentMultiplicity_pos hC
        unfold unsignedNormalizedSummand
        rw [abs_mul, abs_inv, abs_of_nonneg (by positivity),
          componentPotentialOrZero_of_finite hC]
        calc
          _ ≤ 1 * |(componentPotential (normalizedHeight ω) i.1.1 hC x : ℝ)| := by
            exact mul_le_mul_of_nonneg_right ((inv_le_one₀ (by positivity)).mpr hm) (abs_nonneg _)
          _ ≤ (M : ℝ) + 1 := by
            rw [one_mul]
            exact (abs_componentPotential_le_dualRadius _ _ _ _).trans (hI hr)
      · rw [abs_zero]
        positivity
    _ = _ := by simp [nsmul_eq_mul, mul_add]

private lemma withSigns_coherent (I : Set ℝ) (x : Lattice) (s : Finset OddFaceIndex) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) => withSigns I x h) := by
  intro ω η hω hη hf ε
  change markedValue I x ω (fun i => ε (componentIndex hω i)) =
    markedValue I x η (fun i =>
      transportSigns (physicalComponents_eq_of_selectedField_eq hf hω hη) ε (componentIndex hη i))
  rw [markedValue_eq_of_selectedField_eq I x hf hω hη]
  congr 1
  funext i
  exact (transportSigns_componentIndex hf hω hη ε i).symm

private lemma expect_withSigns_mul_eq_zero {I J : Set ℝ} {x y : Lattice}
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (hvanish : ∀ i j : s, componentIndex hgood i = componentIndex hgood j →
      ActiveAt I i.1 x ω → ¬ ActiveAt J j.1 y ω) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      withSigns I x hgood ε * withSigns J y hgood ε) = 0 := by
  unfold withSigns markedValue
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro j _hj
  calc
    _ = markedCoefficient I i.1 x ω * markedCoefficient J j.1 y ω *
        (𝔼 ε : physicalComponents s hgood → Bool,
          ComponentSigns.spin (ε (componentIndex hgood i)) *
          ComponentSigns.spin (ε (componentIndex hgood j))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro ε _he
      ring
    _ = 0 := by
      rw [ComponentSigns.expect_spin_pair]
      by_cases hij : componentIndex hgood i = componentIndex hgood j
      · by_cases hi : ActiveAt I i.1 x ω
        · simp [markedCoefficient, hvanish i j hij hi]
        · simp [markedCoefficient, hi]
      · simp [hij]

private theorem integrable_value_mul (D : StationaryModel)
    (I J : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (x y : Lattice) : Integrable (fun ω => value I M x ω * value J M y ω) D.π := by
  let GI := phaseField I M hI
  let GJ := phaseField J M hJ
  apply Integrable.of_bound
    ((measurable_cylinder I (candidates M x) x).mul
      (measurable_cylinder J (candidates M y) y)).aestronglyMeasurable (GI.bound * GJ.bound)
  filter_upwards [] with ω
  have hi : ‖value I M x ω‖ ≤ GI.bound := by
    simpa [GI, phaseField, phaseValue, phaseAnchor] using GI.norm_le 0 ω x
  have hj : ‖value J M y ω‖ ≤ GJ.bound := by
    simpa [GJ, phaseField, phaseValue, phaseAnchor] using GJ.norm_le 0 ω y
  change ‖value I M x ω * value J M y ω‖ ≤ GI.bound * GJ.bound
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

private theorem setIntegral_value_mul_eq_zero_on {D : StationaryModel}
    (S : CoherentE3Input D)
    (I J : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (x y : Lattice) {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (s : Finset OddFaceIndex) (hgood : ∀ᵐ ω ∂D.π.restrict A, GoodSeeds s ω)
    (hcover : ∀ᵐ ω ∂D.π.restrict A, ∀ i, (ActiveAt I i x ω ∨ ActiveAt J i y ω) → i ∈ s)
    (hvanish : ∀ {ω : Environment} (i j : OddFaceIndex),
      j.1 ∈ complementComponent (normalizedHeight ω) i.1 →
      ActiveAt I i x ω → ¬ ActiveAt J j y ω) :
    (∫ ω in A, value I M x ω * value J M y ω ∂D.π) = 0 := by
  let B := (s.card : ℝ) * ((M : ℝ) + 1)
  let F : SelectedSignObservable s (B * B) := {
    apply h ε := withSigns I x h ε * withSigns J y h ε
    bounded h ε := by
      rw [abs_mul]
      exact mul_le_mul (abs_withSigns_le hI x h ε) (abs_withSigns_le hJ y h ε)
        (abs_nonneg _) (by dsimp [B]; positivity)
    coherent := SelectedFieldCoherent.mul (withSigns_coherent I x s) (withSigns_coherent J y s) }
  have hae : (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π.restrict A] fun ω => value I M x ω * value J M y ω := by
    filter_upwards [hgood, hcover] with ω hs hc
    rw [dif_pos hs]
    change withSigns I x hs (actualComponentSigns hs) *
      withSigns J y hs (actualComponentSigns hs) = _
    rw [withSigns_actual, withSigns_actual]
    congr 1
    · exact cylinder_eq_of_active_subset I
        (fun i h => hc i (Or.inl h))
        (fun _ h => mem_candidates_of_active hI h)
    · exact cylinder_eq_of_active_subset J
        (fun i h => hc i (Or.inr h))
        (fun _ h => mem_candidates_of_active hJ h)
  have hint := (integrable_value_mul D I J M hI hJ x y).integrableOn (s := A)
  have hfair := S.fair_sign_observable s _ F A hA (hint.congr hae.symm)
  rw [← integral_congr_ae hae, hfair]
  apply integral_eq_zero_of_ae
  filter_upwards [] with ω
  by_cases hgood : GoodSeeds s ω
  · rw [dif_pos hgood]
    exact expect_withSigns_mul_eq_zero hgood
      (fun i j hij => hvanish i.1 j.1 (mem_complementComponent_of_componentIndex_eq hgood hij))
  · simp only [dif_neg hgood, Pi.zero_apply]

private theorem setIntegral_value_mul_eq_zero {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (I J : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (x y : Lattice) {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hvanish : ∀ {ω : Environment} (i j : OddFaceIndex),
      j.1 ∈ complementComponent (normalizedHeight ω) i.1 →
      ActiveAt I i x ω → ¬ ActiveAt J j y ω) :
    (∫ ω in A, value I M x ω * value J M y ω ∂D.π) = 0 := by
  let s := candidates M x ∪ candidates M y
  refine setIntegral_value_mul_eq_zero_on S I J M hI hJ x y hA s
    (ae_restrict_of_ae (ae_goodSeeds D hfinite s)) (ae_of_all _ ?_) hvanish
  intro ω i hi
  exact hi.elim (fun h => Finset.mem_union_left _ (mem_candidates_of_active hI h))
    (fun h => Finset.mem_union_right _ (mem_candidates_of_active hJ h))

private theorem setIntegral_value_mul_eq_zero_of_finite_marks {D : StationaryModel}
    (S : CoherentE3Input D) (I J : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (x y : Lattice) {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hvanish : ∀ {ω : Environment} (i j : OddFaceIndex),
      j.1 ∈ complementComponent (normalizedHeight ω) i.1 →
      ActiveAt I i x ω → ¬ ActiveAt J j y ω) :
    (∫ ω in A, value I M x ω * value J M y ω ∂D.π) = 0 := by
  let s := candidates M x ∪ candidates M y
  let T (t : s.powerset) : Set Environment :=
    A ∩ {ω | s.filter (fun i => FiniteComponentAt i.1 ω) = t.1}
  have hm (t : s.powerset) : MeasurableSet[selectedGeometrySigma] (T t) := by
    apply hA.inter
    have ht := Finset.mem_powerset.mp t.2
    rw [show {ω : Environment | s.filter (fun i => FiniteComponentAt i.1 ω) = t.1} =
        ⋂ i : s, {ω | FiniteComponentAt i.1.1 ω ↔ i.1 ∈ t.1} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i
        rw [← h]
        simp [i.2]
      · intro h
        ext i
        by_cases hi : i ∈ s
        · simpa only [Finset.mem_filter, hi, true_and] using h ⟨i, hi⟩
        · exact ⟨fun h => (hi (Finset.mem_filter.mp h).1).elim, fun h => (hi (ht h)).elim⟩]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i.1 ∈ t.1
    · simpa only [hi, iff_true] using measurableSet_selectedFiniteComponent i.1
    · rw [show {ω : Environment | FiniteComponentAt i.1.1 ω ↔ i.1 ∈ t.1} =
          {ω | FiniteComponentAt i.1.1 ω}ᶜ by
        ext ω
        simp [hi]]
      exact (measurableSet_selectedFiniteComponent i.1).compl
  have hd : Pairwise fun t u => Disjoint (T t) (T u) := by
    intro t u hne
    apply Set.disjoint_left.mpr
    intro ω ht hu
    exact hne (Subtype.ext (ht.2.symm.trans hu.2))
  have hU : (⋃ t, T t) = A := by
    ext ω
    constructor
    · intro hw
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hw
      exact ht.1
    · intro hw
      exact Set.mem_iUnion.mpr ⟨⟨_, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, hw, rfl⟩
  have hint := integrable_value_mul D I J M hI hJ x y
  rw [← hU, integral_iUnion_fintype (fun t => selectedGeometrySigma_le _ (hm t)) hd
    (fun t => hint.integrableOn (s := T t))]
  apply Finset.sum_eq_zero
  intro t _
  have hmem := ae_restrict_mem (μ := D.π) (selectedGeometrySigma_le _ (hm t))
  refine setIntegral_value_mul_eq_zero_on S I J M hI hJ x y (hm t) t.1 ?_ ?_ hvanish
  · filter_upwards [hmem] with ω hω
    intro i hi
    rw [← hω.2] at hi
    exact (Finset.mem_filter.mp hi).2
  · filter_upwards [hmem] with ω hω
    intro i hi
    rw [← hω.2]
    exact Finset.mem_filter.mpr (hi.elim
      (fun h => ⟨Finset.mem_union_left _ (mem_candidates_of_active hI h), h.1⟩)
      (fun h => ⟨Finset.mem_union_right _ (mem_candidates_of_active hJ h), h.1⟩))

/-- Disjoint sets of actual radii are orthogonal at any two faces. -/
theorem integral_value_mul_eq_zero_of_disjoint {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) (x y : Lattice) :
    (∫ ω, value I M x ω * value J M y ω ∂D.π) = 0 := by
  simpa only [Measure.restrict_univ] using setIntegral_value_mul_eq_zero
    S hfinite I J M hI hJ x y MeasurableSet.univ (by
      rintro ω i j hmem ⟨hCi, _hpi, hi⟩ ⟨hCj, _hpj, hj⟩
      rw [dualRadius_eq_of_mem_complementComponent hCi hCj hmem] at hj
      exact Set.disjoint_left.mp hIJ hi hj)

private theorem not_activeAt_of_dist {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    {x y : Lattice} (hxy : (M : ℝ) < lInfinityDist x y)
    {ω : Environment} {i j : OddFaceIndex}
    (hmem : j.1 ∈ complementComponent (normalizedHeight ω) i.1) :
    ActiveAt I i x ω → ¬ ActiveAt I j y ω := by
  rintro ⟨hCi, hpi, hi⟩ ⟨hCj, hpj, _hj⟩
  have hp : componentPotential (normalizedHeight ω) i.1 hCi y ≠ 0 := by
    rw [← componentPotential_eq_of_mem hmem hCj hCi]
    exact hpj
  have hd := dist_le_dualRadius_sub_one hCi
    (mem_dualFill_of_componentPotential_ne_zero hCi hpi)
    (mem_dualFill_of_componentPotential_ne_zero hCi hp)
  rw [dist_comm, dist_integerToPlane] at hd
  have hr : dualRadius (normalizedHeight ω) i.1 hCi ≤ (M : ℝ) + 1 := hI hi
  linarith

/-- Two faces farther apart than the upper bound on the fill diameter have
zero covariance for the bounded radius selection. -/
theorem integral_value_mul_eq_zero_of_dist {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    {x y : Lattice} (hxy : (M : ℝ) < lInfinityDist x y) :
    (∫ ω, value I M x ω * value I M y ω ∂D.π) = 0 := by
  simpa only [Measure.restrict_univ] using setIntegral_value_mul_eq_zero
    S hfinite I I M hI hI x y MeasurableSet.univ
    (fun _ _ hmem => not_activeAt_of_dist hI hxy hmem)

/-- Every planar radius band is centred conditional on the selected
even-spin configuration. -/
theorem ae_condExp_planarCylinder_eq_zero {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (I : Set ℝ) (M : ℕ) (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1))
    (x : Lattice) :
    D.π[(fun ω => RealPlanarRadiusCutoff.cylinder I (candidates M x) x ω) |
      selectedGeometrySigma] =ᵐ[D.π] 0 := by
  let J := (fun r : ℝ => r + 2) ⁻¹' I
  let s := candidates M x
  let B := (s.card : ℝ) * ((M : ℝ) + 1)
  let F : SelectedSignObservable s B :=
    ⟨fun h => withSigns J x h, fun h ε => abs_withSigns_le hI x h ε, withSigns_coherent J x s⟩
  have hmean {ω : Environment} (hs : GoodSeeds s ω) :
      (𝔼 ε : physicalComponents s hs → Bool, F.apply hs ε) = 0 := by
    change (𝔼 ε : physicalComponents s hs → Bool, withSigns J x hs ε) = 0
    unfold withSigns markedValue
    rw [Finset.expect_sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_expect, ComponentSigns.expect_spin_eval, mul_zero]
  have hae : (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π] fun ω => value J M x ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hs
    rw [dif_pos hs]
    exact withSigns_actual J x hs
  have hint : Integrable (value J M x) D.π := by
    let field := phaseField J M hI
    apply Integrable.of_bound (measurable_cylinder J s x).aestronglyMeasurable field.bound
    filter_upwards [] with ω
    change ‖value J M x ω‖ ≤ field.bound
    simpa [field, phaseField, phaseValue, phaseAnchor] using field.norm_le 0 ω x
  simp_rw [RealPlanarRadiusCutoff.cylinder_eq_dual_cylinder]
  change D.π[value J M x | selectedGeometrySigma] =ᵐ[D.π] 0
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq selectedGeometrySigma_le hint
    (fun _ _ _ => by simp [IntegrableOn]) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro A hA _
  simp only [Pi.zero_apply, integral_zero]
  symm
  have haeA : (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π.restrict A] fun ω => value J M x ω := ae_restrict_of_ae hae
  rw [← integral_congr_ae haeA,
    S.fair_sign_observable s B F A hA (hint.integrableOn.congr haeA.symm)]
  apply integral_eq_zero_of_ae
  filter_upwards [] with ω
  split_ifs with hs
  · exact hmean hs
  · rfl

private theorem planarCutoff_mul_eq_zero_of_setIntegral {D : StationaryModel}
    {L : ℝ} (x y : Lattice)
    (hzero : ∀ {A : Set Environment}, MeasurableSet[selectedGeometrySigma] A →
      ∫ ω in A, value (Set.Iic (L - 2)) ⌊L⌋₊ x ω * value (Set.Iic (L - 2)) ⌊L⌋₊ y ω
        ∂D.π = 0) :
    let f := fun ω =>
      RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ x) x ω *
        RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ y) y ω
    D.π[f | selectedGeometrySigma] =ᵐ[D.π] 0 ∧ (∫ ω, f ω ∂D.π) = 0 := by
  dsimp only
  simp_rw [RealPlanarRadiusCutoff.cylinder_Iic_eq_dual]
  have hI : Set.Iic (L - 2) ⊆ Set.Iic ((⌊L⌋₊ : ℝ) + 1) :=
    Set.Iic_subset_Iic.mpr (by linarith [Nat.lt_floor_add_one L])
  refine ⟨?_, by simpa only [Measure.restrict_univ, value] using hzero MeasurableSet.univ⟩
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq selectedGeometrySigma_le
    (integrable_value_mul D _ _ _ hI hI x y) (fun _ _ _ => by simp [IntegrableOn]) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro A hA _
  simpa only [value, Pi.zero_apply, integral_zero] using (hzero hA).symm

/-- At distances larger than the cutoff, the product of the two cumulative
planar cutoff values has conditional and unconditional mean zero. -/
theorem planarCutoff_mul_eq_zero_of_dist {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {L : ℝ} (hL : 0 ≤ L) {x y : Lattice} (hxy : L < lInfinityDist x y) :
    let f := fun ω =>
      RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ x) x ω *
        RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ y) y ω
    D.π[f | selectedGeometrySigma] =ᵐ[D.π] 0 ∧ (∫ ω, f ω ∂D.π) = 0 := by
  have hI : Set.Iic (L - 2) ⊆ Set.Iic ((⌊L⌋₊ : ℝ) + 1) :=
    Set.Iic_subset_Iic.mpr (by linarith [Nat.lt_floor_add_one L])
  exact planarCutoff_mul_eq_zero_of_setIntegral x y (fun hA =>
    setIntegral_value_mul_eq_zero S hfinite _ _ _ hI hI x y hA
      (fun _ _ hmem => not_activeAt_of_dist hI ((Nat.floor_le hL).trans_lt hxy) hmem))

/-- Only the finite components selected by the two observations enter the
covariance-range argument. -/
theorem planarCutoff_mul_eq_zero_of_dist_of_coherentSigns {D : StationaryModel}
    (S : CoherentE3Input D)
    {L : ℝ} (hL : 0 ≤ L) {x y : Lattice} (hxy : L < lInfinityDist x y) :
    let f := fun ω =>
      RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ x) x ω *
        RealPlanarRadiusCutoff.cylinder (Set.Iic L) (candidates ⌊L⌋₊ y) y ω
    D.π[f | selectedGeometrySigma] =ᵐ[D.π] 0 ∧ (∫ ω, f ω ∂D.π) = 0 := by
  have hI : Set.Iic (L - 2) ⊆ Set.Iic ((⌊L⌋₊ : ℝ) + 1) :=
    Set.Iic_subset_Iic.mpr (by linarith [Nat.lt_floor_add_one L])
  exact planarCutoff_mul_eq_zero_of_setIntegral x y (fun hA =>
    setIntegral_value_mul_eq_zero_of_finite_marks S _ _ _ hI hI x y hA
      (fun _ _ hmem => not_activeAt_of_dist hI ((Nat.floor_le hL).trans_lt hxy) hmem))

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open SquareIce.Components SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open AugmentedCutoffSpectral
open scoped InnerProduct ComplexConjugate
open InnerProductSpace

noncomputable section

private lemma inner_translate_eq_zero (D : StationaryModel)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (x y : Lattice)
    (hzero : ∀ u v : Lattice, lInfinityDist u v = lInfinityDist x y →
      (∫ ω, value I M u ω * value J M v ω ∂D.π) = 0) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D J M hJ)⟫_ℂ = 0 := by
  let V := translateLp D 2 x (observable D I M hI)
  let W := translateLp D 2 y (observable D J M hJ)
  let r : PhaseAugmented.Ω → ℝ := fun a => phaseValue I M a.2 x a.1 * phaseValue J M a.2 y a.1
  have hrep : (fun a => ⟪V a, W a⟫_ℂ) =ᵐ[law D] fun a => (r a : ℂ) := by
    filter_upwards [translateLp_observable D hI x, translateLp_observable D hJ y] with a hi hj
    dsimp only [V, W]
    rw [hi, hj]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp := (L2.integrable_inner (𝕜 := ℂ) V W).congr hrep
  change ⟪V, W⟫_ℂ = 0
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp]
  have hphase (σ : Phase) : (∫ ω, (r (ω, σ) : ℂ) ∂D.π) = 0 := by
    let z := phaseAnchor σ
    let f := fun ω => value I M (x - z) ω * value J M (y - z) ω
    have hf : (∫ ω, f ω ∂D.π) = 0 :=
      hzero (x - z) (y - z) (by simp [lInfinityDist, sub_eq_add_neg])
    change (∫ ω, (f (translate z ω) : ℂ) ∂D.π) = 0
    rw [integral_complex_ofReal]
    have hshift : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
      MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
    exact (congrArg Complex.ofReal (hshift.trans hf)).trans Complex.ofReal_zero
  simp_rw [hphase, integral_zero]

theorem inner_translate_eq_zero_of_dist {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    {x y : Lattice} (hxy : (M : ℝ) < lInfinityDist x y) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D I M hI)⟫_ℂ = 0 :=
  inner_translate_eq_zero D hI hI x y (fun _ _ h =>
    integral_value_mul_eq_zero_of_dist S hfinite hI (h.symm ▸ hxy))

theorem inner_translate_eq_zero_of_disjoint {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) (x y : Lattice) :
    ⟪translateLp D 2 x (observable D I M hI),
      translateLp D 2 y (observable D J M hJ)⟫_ℂ = 0 :=
  inner_translate_eq_zero D hI hJ x y (fun u v _ =>
    integral_value_mul_eq_zero_of_disjoint S hfinite hI hJ hIJ u v)

/-- The second moments add for disjoint selections of radii. -/
theorem norm_observable_union_sq {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (hU : I ∪ J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) :
    ‖observable D (I ∪ J) M hU‖ ^ 2 =
      ‖observable D I M hI‖ ^ 2 + ‖observable D J M hJ‖ ^ 2 := by
  have h := inner_translate_eq_zero_of_disjoint S hfinite hI hJ hIJ 0 0
  rw [translateLp_zero, translateLp_zero] at h
  rw [observable_union D hI hJ hU hIJ]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h

theorem norm_observable_sq_le_of_subset {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I J : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : I ⊆ J) :
    ‖observable D I M hI‖ ^ 2 ≤ ‖observable D J M hJ‖ ^ 2 := by
  have hd : Disjoint I (J \ I) := Set.disjoint_left.mpr (fun _ hi hj => hj.2 hi)
  have he : I ∪ (J \ I) = J := by
    ext r
    constructor
    · rintro (hi | hj)
      · exact hIJ hi
      · exact hj.1
    · intro hj
      by_cases hi : r ∈ I
      · exact Or.inl hi
      · exact Or.inr ⟨hj, hi⟩
  have h := norm_observable_union_sq S hfinite hI (fun _ h => hJ h.1)
    (he.symm ▸ hJ) hd
  simp only [he] at h
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

end
end SquareIce.Analysis.RealRadiusCutoffSpectral
