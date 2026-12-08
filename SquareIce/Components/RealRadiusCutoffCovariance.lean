import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.CoherentE3Consumer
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
open PhaseAugmented

noncomputable section

private lemma activeAt_iff_of_selectedField_eq {I : Set ℝ} {x : Lattice}
    {ω η : Environment} (hf : selectedField ω = selectedField η)
    {i : OddFaceIndex} (hω : FiniteComponentAt i.1 ω) (hη : FiniteComponentAt i.1 η) :
    ActiveAt I i x ω ↔ ActiveAt I i x η := by
  have hpot := componentPotential_eq_of_selectedField_eq hf i.1 hω hη
  have hrad := dualRadius_eq_of_selectedField_eq hf i.1 hω hη
  constructor
  · rintro ⟨_hf, hp, hr⟩
    exact ⟨hη, by rwa [← hpot], by rwa [← hrad]⟩
  · rintro ⟨_hf, hp, hr⟩
    exact ⟨hω, by rwa [hpot], by rwa [hrad]⟩

private def coefficient (I : Set ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : ℝ :=
  if ActiveAt I i x ω then unsignedNormalizedSummand i x ω else 0

private def withSigns (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ i : s, coefficient I i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))

private lemma withSigns_actual (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) :
    withSigns I x hgood (actualComponentSigns hgood) = cylinder I s x ω := by
  unfold withSigns cylinder coefficient
  rw [← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : ActiveAt I i.1 x ω
  · simp only [ha, if_true, spin_actualComponentSigns_componentIndex]
    unfold unsignedNormalizedSummand normalizedSummand AEActualBandData.saturatedSummand
    ring
  · simp [ha]

private lemma abs_withSigns_le {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (ε : physicalComponents s hgood → Bool) :
    |withSigns I x hgood ε| ≤ (s.card : ℝ) * ((M : ℝ) + 1) := by
  unfold withSigns
  calc
    |∑ i : s, coefficient I i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))|
      ≤ ∑ i : s, |coefficient I i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : s, ((M : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [abs_mul, ComponentSigns.spin_abs, mul_one]
      unfold coefficient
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
  unfold withSigns
  apply Finset.sum_congr rfl
  intro i _hi
  rw [transportSigns_componentIndex hf hω hη ε i]
  unfold coefficient
  rw [activeAt_iff_of_selectedField_eq hf (hω i.1 i.2) (hη i.1 i.2),
    unsignedNormalizedSummand_eq_of_selectedField_eq hf hω hη i x]

private lemma mem_component_of_same_index {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) {i j : s}
    (hij : componentIndex hgood i = componentIndex hgood j) :
    j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 := by
  have hj := (mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
    (seed_mem_complementComponent (normalizedHeight ω) j.1.1)
  change j.1 ∈ physicalComponent hgood j at hj
  have hc : physicalComponent hgood i = physicalComponent hgood j :=
    congrArg Subtype.val hij
  rw [← hc] at hj
  exact (mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hj

private lemma radius_eq_of_mem_component {h : Lattice → ℤ} {i j : Lattice}
    (hi : (complementComponent h i).Finite) (hj : (complementComponent h j).Finite)
    (hij : j ∈ complementComponent h i) : dualRadius h j hj = dualRadius h i hi := by
  let f : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have heq : (⟨complementComponent h j, hj⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h i, hi⟩ :=
    PSigma.ext (SaturatedActualPhase.complementComponent_eq_of_mem hij) (proof_irrel_heq _ _)
  change f ⟨complementComponent h j, hj⟩ = f ⟨complementComponent h i, hi⟩
  exact congrArg f heq

private lemma expect_withSigns_mul_eq_zero {I J : Set ℝ} {x y : Lattice}
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (hvanish : ∀ i j : s, componentIndex hgood i = componentIndex hgood j →
      ActiveAt I i.1 x ω → ¬ ActiveAt J j.1 y ω) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      withSigns I x hgood ε * withSigns J y hgood ε) = 0 := by
  unfold withSigns
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro j _hj
  calc
    _ = coefficient I i.1 x ω * coefficient J j.1 y ω *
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
        · simp [coefficient, hvanish i j hij hi]
        · simp [coefficient, hi]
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
  let B := (s.card : ℝ) * ((M : ℝ) + 1)
  let F : SelectedSignObservable s (B * B) := {
    apply h ε := withSigns I x h ε * withSigns J y h ε
    bounded h ε := by
      rw [abs_mul]
      exact mul_le_mul (abs_withSigns_le hI x h ε) (abs_withSigns_le hJ y h ε)
        (abs_nonneg _) (by dsimp [B]; positivity)
    coherent := SelectedFieldCoherent.mul (withSigns_coherent I x s) (withSigns_coherent J y s) }
  have hae : (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π] fun ω => value I M x ω * value J M y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    rw [dif_pos hgood]
    change withSigns I x hgood (actualComponentSigns hgood) *
      withSigns J y hgood (actualComponentSigns hgood) = _
    rw [withSigns_actual, withSigns_actual]
    congr 1
    · exact cylinder_eq_of_active_subset I
        (fun _ h => Finset.mem_union_left _ (mem_candidates_of_active hI h))
        (fun _ h => mem_candidates_of_active hI h)
    · exact cylinder_eq_of_active_subset J
        (fun _ h => Finset.mem_union_right _ (mem_candidates_of_active hJ h))
        (fun _ h => mem_candidates_of_active hJ h)
  have haeA : (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π.restrict A] fun ω => value I M x ω * value J M y ω := ae_restrict_of_ae hae
  have hint := (integrable_value_mul D I J M hI hJ x y).integrableOn (s := A)
  have hfair := S.fair_sign_observable s _ F A hA (hint.congr haeA.symm)
  rw [← integral_congr_ae haeA, hfair]
  apply integral_eq_zero_of_ae
  filter_upwards [] with ω
  by_cases hgood : GoodSeeds s ω
  · rw [dif_pos hgood]
    exact expect_withSigns_mul_eq_zero hgood
      (fun i j hij => hvanish i.1 j.1 (mem_component_of_same_index hgood hij))
  · simp only [dif_neg hgood, Pi.zero_apply]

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
      rw [radius_eq_of_mem_component hCi hCj hmem] at hj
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
    unfold withSigns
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
  dsimp only
  simp_rw [RealPlanarRadiusCutoff.cylinder_Iic_eq_dual]
  have hI : Set.Iic (L - 2) ⊆ Set.Iic ((⌊L⌋₊ : ℝ) + 1) :=
    Set.Iic_subset_Iic.mpr (by linarith [Nat.lt_floor_add_one L])
  have hd := (Nat.floor_le hL).trans_lt hxy
  have hzero {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A) :
      ∫ ω in A, value (Set.Iic (L - 2)) ⌊L⌋₊ x ω * value (Set.Iic (L - 2)) ⌊L⌋₊ y ω
        ∂D.π = 0 :=
    setIntegral_value_mul_eq_zero S hfinite _ _ _ hI hI x y hA
      (fun _ _ hmem => not_activeAt_of_dist hI hd hmem)
  refine ⟨?_, integral_value_mul_eq_zero_of_dist S hfinite hI hd⟩
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq selectedGeometrySigma_le
    (integrable_value_mul D _ _ _ hI hI x y) (fun _ _ _ => by simp [IntegrableOn]) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro A hA _
  simpa only [value, Pi.zero_apply, integral_zero] using (hzero hA).symm

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
