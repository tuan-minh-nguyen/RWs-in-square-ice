import SquareIce.Components.Bands.ComponentNormalizedSaturatedBand

/-!
# Normalized fields selected by their actual component radius

A radius set selects an entire physical component. In the sum over its odd
faces, inverse cardinality gives one copy of its signed potential. Every
active term lies in a finite box whenever the radius set is bounded above.
-/

open scoped BigOperators InnerProduct ComplexConjugate
open Classical MeasureTheory

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentTranslation
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- A finite component contributes at `x` when its potential is nonzero there
and its actual radius belongs to `I`. -/
def ActiveAt (I : Set ℝ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
      dualRadius (normalizedHeight ω) i.1 hC ∈ I

theorem measurableSet_activeAt (I : Set ℝ) (i : OddFaceIndex) (x : Lattice) :
    MeasurableSet {ω | ActiveAt I i x ω} := by
  apply measurableSet_of_heightLocallyPersistent
  rintro ω ⟨hC, hp, hr⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt i.1 η := by
    change (complementComponent (normalizedHeight η) i.1).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  have hdata := componentData_eq_of_agree_on_box hC hCη hagree
    (containedInBox_finiteCoordinateBound hC) x
  rw [hdata.2.1, hdata.2.2.2.1]
  exact ⟨hp, hr⟩

theorem activeAt_Iic_natFloor_iff {L : ℝ} (hL : 0 ≤ L)
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    ActiveAt (Set.Iic (⌊L⌋₊ : ℝ)) i x ω ↔ ActiveAt (Set.Iic L) i x ω := by
  constructor
  · rintro ⟨hC, hp, hr⟩
    exact ⟨hC, hp, (dualRadius_le_iff_le_natFloor hC hL).mpr hr⟩
  · rintro ⟨hC, hp, hr⟩
    exact ⟨hC, hp, (dualRadius_le_iff_le_natFloor hC hL).mp hr⟩

/-- The odd faces in a lattice box about the evaluation face. -/
def candidates (M : ℕ) (x : Lattice) : Finset OddFaceIndex :=
  (Set.Finite.preimage Subtype.val_injective.injOn
    (centeredFaceBox x M).finite_toSet).toFinset

@[simp] theorem mem_candidates {M : ℕ} {x : Lattice} {i : OddFaceIndex} :
    i ∈ candidates M x ↔ i.1 ∈ centeredFaceBox x M := by
  simp [candidates]

theorem mem_candidates_of_active {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1))
    {i : OddFaceIndex} {x : Lattice} {ω : Environment} (hi : ActiveAt I i x ω) :
    i ∈ candidates M x := by
  obtain ⟨hC, hp, hr⟩ := hi
  exact mem_candidates.mpr (seed_mem_centeredFaceBox_of_active_of_dualRadius_le
    i.2 hC hp (hI hr))

/-- The normalized signed sum over the supplied finite set of odd faces. -/
def cylinder (I : Set ℝ) (s : Finset OddFaceIndex) (x : Lattice)
    (ω : Environment) : ℝ :=
  ∑ i ∈ s, if ActiveAt I i x ω then normalizedSummand i x ω else 0

theorem measurable_cylinder (I : Set ℝ) (s : Finset OddFaceIndex) (x : Lattice) :
    Measurable (cylinder I s x) := by
  apply Finset.measurable_sum
  intro i _hi
  exact Measurable.ite (measurableSet_activeAt I i x)
    (measurable_normalizedSummand i x) measurable_const

theorem cylinder_eq_of_active_subset (I : Set ℝ) {s t : Finset OddFaceIndex}
    {x : Lattice} {ω : Environment} (hs : ∀ i, ActiveAt I i x ω → i ∈ s)
    (ht : ∀ i, ActiveAt I i x ω → i ∈ t) :
    cylinder I s x ω = cylinder I t x ω := by
  unfold cylinder
  let f := fun i => if ActiveAt I i x ω then normalizedSummand i x ω else 0
  have hleft : (∑ i ∈ s, f i) = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_left
      (fun i _hi his => if_neg (fun h => his (hs i h)))
  have hright : (∑ i ∈ t, f i) = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_right
      (fun i _hi hit => if_neg (fun h => hit (ht i h)))
  exact hleft.trans hright.symm

/-- For disjoint radius sets, each potential enters at most one of the sums. -/
theorem cylinder_union (I J : Set ℝ) (hIJ : Disjoint I J)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    cylinder (I ∪ J) s x ω = cylinder I s x ω + cylinder J s x ω := by
  unfold cylinder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  have hactive : ActiveAt (I ∪ J) i x ω ↔ ActiveAt I i x ω ∨ ActiveAt J i x ω := by
    constructor
    · rintro ⟨hC, hp, hr | hr⟩
      · exact Or.inl ⟨hC, hp, hr⟩
      · exact Or.inr ⟨hC, hp, hr⟩
    · rintro (⟨hC, hp, hr⟩ | ⟨hC, hp, hr⟩)
      · exact ⟨hC, hp, Or.inl hr⟩
      · exact ⟨hC, hp, Or.inr hr⟩
  rw [hactive]
  by_cases hI : ActiveAt I i x ω
  · have hJ : ¬ ActiveAt J i x ω := by
      rintro ⟨hC, _hp, hj⟩
      obtain ⟨_hC, _hp, hi⟩ := hI
      exact Set.disjoint_left.mp hIJ hi hj
    simp [hI, hJ]
  · simp [hI]

theorem cylinder_Iic_union_Ioc {R L : ℝ} (hRL : R ≤ L)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    cylinder (Set.Iic L) s x ω =
      cylinder (Set.Iic R) s x ω + cylinder (Set.Ioc R L) s x ω := by
  rw [← Set.Iic_union_Ioc_eq_Iic hRL]
  exact cylinder_union (Set.Iic R) (Set.Ioc R L) (Set.Iic_disjoint_Ioc le_rfl) s x ω

private theorem activeAt_translate (I : Set ℝ) (i : OddFaceIndex)
    {z : Lattice} (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    ActiveAt I i x (translate z ω) ↔
      ActiveAt I ⟨i.1 + z, (oddFace_add_iff hz).2 i.2⟩ (x + z) ω := by
  have hfinite := finiteComponentAt_translate_iff ω hz i.1
  constructor
  · rintro ⟨ht, hp, hr⟩
    let hC := hfinite.mp ht
    refine ⟨hC, ?_, ?_⟩
    · rw [componentPotential_normalizedHeight_translate ω hz i.1 hC ht x] at hp
      exact right_ne_zero_of_mul hp
    · rw [← dualRadius_normalizedHeight_translate ω hz i.1 hC ht]
      exact hr
  · rintro ⟨hC, hp, hr⟩
    let ht := hfinite.mpr hC
    refine ⟨ht, ?_, ?_⟩
    · rw [componentPotential_normalizedHeight_translate ω hz i.1 hC ht x]
      have hsign : evenSpin (normalizedHeight ω) z ≠ 0 := by
        rcases evenSpin_eq_or (normalizedHeight ω) z with h | h <;> simp [h]
      exact mul_ne_zero hsign hp
    · rw [dualRadius_normalizedHeight_translate ω hz i.1 hC ht]
      exact hr

/-- The normalized field on the full lattice, with all contributing odd faces
included when the radius set is bounded by `M + 1`. -/
def value (I : Set ℝ) (M : ℕ) (x : Lattice) (ω : Environment) : ℝ :=
  cylinder I (candidates M x) x ω

/-- Any two finite boxes that contain the contributing odd faces give the
same value. -/
theorem value_eq_of_bounds (I : Set ℝ) {M N : ℕ}
    (hM : I ⊆ Set.Iic ((M : ℝ) + 1)) (hN : I ⊆ Set.Iic ((N : ℝ) + 1))
    (x : Lattice) (ω : Environment) : value I M x ω = value I N x ω :=
  cylinder_eq_of_active_subset I
    (fun _ hi => mem_candidates_of_active hM hi) (fun _ hi => mem_candidates_of_active hN hi)

/-- Selecting a dyadic interval gives the existing normalized actual band. -/
theorem value_Ioc_dyadicScale_eq (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n M : ℕ) (hM : 2 * dyadicScale n ≤ (M : ℝ) + 1)
    (x : Lattice) (ω : Environment) :
    value (Set.Ioc (dyadicScale n) (2 * dyadicScale n)) M x ω =
      ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω := by
  let B := AEActualBandData.dyadicBand D hfinite n
  rw [ComponentNormalized.AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  change cylinder (Set.Ioc (dyadicScale n) (2 * dyadicScale n)) (candidates M x) x ω =
    cylinder (Set.Ioc (dyadicScale n) (2 * dyadicScale n)) (B.seedBoxCandidates x) x ω
  exact cylinder_eq_of_active_subset _
    (fun _ hi => mem_candidates_of_active (fun _ hr => hr.2.trans hM) hi)
    (fun _ hi => B.mem_seedBoxCandidates_of_active hi)

theorem value_translate (I : Set ℝ) (M : ℕ) (x : Lattice)
    {z : Lattice} (hz : EvenFace z) (ω : Environment) :
    value I M x (translate z ω) = value I M (x + z) ω := by
  let e := (AEActualBandData.oddFaceTranslate z hz).symm
  unfold value cylinder
  apply Finset.sum_equiv e
  · intro i
    simp only [mem_candidates, mem_centeredFaceBox]
    change _ ↔ (-(M : ℤ) ≤ (i.1 + z).1 - (x + z).1 ∧
        (i.1 + z).1 - (x + z).1 ≤ (M : ℤ)) ∧
      (-(M : ℤ) ≤ (i.1 + z).2 - (x + z).2 ∧
        (i.1 + z).2 - (x + z).2 ≤ (M : ℤ))
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  · intro i _hi
    change (if ActiveAt I i x (translate z ω)
      then normalizedSummand i x (translate z ω) else 0) =
      if ActiveAt I ⟨i.1 + z, (oddFace_add_iff hz).2 i.2⟩ (x + z) ω
      then normalizedSummand ⟨i.1 + z, (oddFace_add_iff hz).2 i.2⟩ (x + z) ω else 0
    rw [activeAt_translate I i hz x ω,
      ComponentNormalized.AEActualBandData.normalizedSummand_translate ω i hz x]

/-- The same normalized field on each checkerboard phase of the stationary law. -/
def phaseValue (I : Set ℝ) (M : ℕ) (σ : Phase) (x : Lattice)
    (ω : Environment) : ℝ :=
  value I M (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

theorem phaseValue_translate (I : Set ℝ) (M : ℕ) (σ : Phase) (z x : Lattice)
    (ω : Environment) :
    phaseValue I M (σ + phaseIncrement z) x (translate z ω) =
      phaseValue I M σ (x + z) ω := by
  let a := phaseAnchor σ
  let b := phaseAnchor (σ + phaseIncrement z)
  let d := ActualBandData.phaseDisplacement σ z
  have hd : EvenFace d := ActualBandData.evenFace_phaseDisplacement σ z
  have henv : translate b (translate z ω) = translate d (translate a ω) := by
    rw [translate_translate, translate_translate]
    congr 1
    dsimp [d, b, a, ActualBandData.phaseDisplacement]
    abel
  change value I M (x - b) (translate b (translate z ω)) =
    value I M (x + z - a) (translate a ω)
  rw [henv, value_translate I M (x - b) hd]
  apply congrArg (fun y => value I M y (translate a ω))
  dsimp [d, b, a, ActualBandData.phaseDisplacement]
  abel

private theorem norm_value_le (I : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (x : Lattice) (ω : Environment) :
    ‖value I M x ω‖ ≤ (((2 * M + 1) ^ 2 : ℕ) : ℝ) * ((M : ℝ) + 1) := by
  have hcard : (candidates M x).card ≤ (2 * M + 1) ^ 2 := by
    rw [← card_centeredFaceBox x M]
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun i hi => mem_candidates.mp hi) Subtype.val_injective.injOn
  unfold value cylinder
  calc
    ‖∑ i ∈ candidates M x, if ActiveAt I i x ω then normalizedSummand i x ω else 0‖
      ≤ ∑ i ∈ candidates M x, ‖if ActiveAt I i x ω then normalizedSummand i x ω else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ candidates M x, ((M : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro i _hi
      split_ifs with hi
      · obtain ⟨hC, _hp, hr⟩ := hi
        rw [Real.norm_eq_abs]
        refine (ComponentNormalized.AEActualBandData.abs_normalizedSummand_le_abs_saturatedSummand
          i hC x).trans ?_
        unfold AEActualBandData.saturatedSummand
        have hs : |(oddSpin (normalizedHeight ω) i.1 : ℝ)| = 1 := by
          rcases oddSpin_eq_or (normalizedHeight ω) i.1 with hs | hs <;> simp [hs]
        rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
        exact (abs_componentPotential_le_dualRadius _ _ _ _).trans (hI hr)
      · rw [norm_zero]
        positivity
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- The bounded covariant field for any radius set contained in `(-∞, M + 1]`. -/
def phaseField (I : Set ℝ) (M : ℕ) (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) :
    BoundedCovariantPhaseFaceField where
  toFun σ ω x := phaseValue I M σ x ω
  measurable_toFun σ x :=
    (measurable_cylinder I (candidates M (x - phaseAnchor σ)) _).comp
      (measurable_translate (phaseAnchor σ))
  bound := (((2 * M + 1) ^ 2 : ℕ) : ℝ) * ((M : ℝ) + 1)
  norm_le σ ω x := norm_value_le I M hI (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)
  covariant σ z ω x := phaseValue_translate I M σ z x ω

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff

namespace SquareIce.Analysis.RealRadiusCutoffSpectral

open Set MeasureTheory InnerProductSpace SquareIce.InfiniteVolume
open PhaseAugmented ComponentBandBridge ComponentBandBridge.RealRadiusCutoff
open AugmentedCutoffSpectral

noncomputable section

/-- The real cutoff evaluated at the origin on the augmented stationary law. -/
def observable (D : StationaryModel) (I : Set ℝ) (M : ℕ)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) : H D :=
  fieldObservable D (phaseField I M hI)

theorem translateLp_observable (D : StationaryModel) {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (x : Lattice) :
    translateLp D 2 x (observable D I M hI) =ᵐ[law D]
      fun a => (phaseValue I M a.2 x a.1 : ℂ) :=
  translateLp_fieldObservable D (phaseField I M hI) x

/-- The augmented second moment averages the original second moment at
the two phase anchors, with the original law in both integrals. -/
theorem norm_observable_sq_eq_integral (D : StationaryModel) {I : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) :
    ‖observable D I M hI‖ ^ 2 =
      ∫ σ, (∫ ω, value I M (0 - phaseAnchor σ) ω ^ 2 ∂D.π) ∂phaseLaw := by
  let V := observable D I M hI
  let r : PhaseAugmented.Ω → ℝ := fun a => phaseValue I M a.2 0 a.1 ^ 2
  have hcoe := translateLp_observable D hI 0
  rw [translateLp_zero] at hcoe
  have hrep : (fun a => ⟪V a, V a⟫_ℂ) =ᵐ[law D] fun a => (r a : ℂ) := by
    filter_upwards [hcoe] with a ha
    rw [show V a = (phaseValue I M a.2 0 a.1 : ℂ) from ha]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, r]
    norm_cast
    ring
  have hcomp := (L2.integrable_inner (𝕜 := ℂ) V V).congr hrep
  have hV := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) V
  rw [L2.inner_def, integral_congr_ae hrep, integral_prod_symm _ hcomp] at hV
  have hphase (σ : Phase) :
      (∫ ω, (r (ω, σ) : ℂ) ∂D.π) =
        ((∫ ω, value I M (0 - phaseAnchor σ) ω ^ 2 ∂D.π : ℝ) : ℂ) := by
    let z := phaseAnchor σ
    let f := fun ω => value I M (0 - z) ω ^ 2
    change (∫ ω, (f (translate z ω) : ℂ) ∂D.π) = _
    rw [integral_complex_ofReal]
    exact congrArg Complex.ofReal
      (MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f)
  simp_rw [hphase] at hV
  rw [integral_complex_ofReal] at hV
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hV.symm

theorem norm_observable_sq_le_of_integral_le (D : StationaryModel)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) {K : ℝ}
    (hK : ∀ x, (∫ ω, value I M x ω ^ 2 ∂D.π) ≤ K) :
    ‖observable D I M hI‖ ^ 2 ≤ K := by
  rw [norm_observable_sq_eq_integral]
  calc
    _ ≤ ∫ _σ : Phase, K ∂phaseLaw := integral_mono_of_nonneg
      (ae_of_all _ fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (integrable_const K) (ae_of_all _ fun _ => hK _)
    _ = K := by simp

theorem observable_union (D : StationaryModel) {I J : Set ℝ} {M : ℕ}
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1))
    (hU : I ∪ J ⊆ Set.Iic ((M : ℝ) + 1)) (hIJ : Disjoint I J) :
    observable D (I ∪ J) M hU = observable D I M hI + observable D J M hJ := by
  have h₁ := translateLp_observable D hI 0
  have h₂ := translateLp_observable D hJ 0
  have h₃ := translateLp_observable D hU 0
  simp only [translateLp_zero] at h₁ h₂ h₃
  apply Lp.ext
  filter_upwards [h₁, h₂, h₃, Lp.coeFn_add (observable D I M hI) (observable D J M hJ)]
    with a hi hj hu hadd
  rw [hadd, Pi.add_apply, hi, hj, hu, ← Complex.ofReal_add]
  unfold phaseValue value
  rw [cylinder_union _ _ hIJ]

/-- Enlarging the box of candidate seeds preserves the same observable. -/
theorem observable_eq_of_bounds (D : StationaryModel) {I : Set ℝ} {M N : ℕ}
    (hM : I ⊆ Set.Iic ((M : ℝ) + 1)) (hN : I ⊆ Set.Iic ((N : ℝ) + 1)) :
    observable D I M hM = observable D I N hN := by
  have hl := translateLp_observable D hM 0
  have hr := translateLp_observable D hN 0
  simp only [translateLp_zero] at hl hr
  apply Lp.ext
  filter_upwards [hl, hr] with b hb hc
  rw [hb, hc]
  exact congrArg Complex.ofReal (value_eq_of_bounds I hM hN
    (0 - phaseAnchor b.2) (translate (phaseAnchor b.2) b.1))

theorem observable_Ioc_eq_sub_Iic (D : StationaryModel)
    {R L : ℝ} {M : ℕ} (hRL : R ≤ L) (hL : L ≤ (M : ℝ) + 1) :
    observable D (Ioc R L) M (fun _ h => h.2.trans hL) =
      observable D (Iic L) M (Iic_subset_Iic.mpr hL) -
        observable D (Iic R) M (Iic_subset_Iic.mpr (hRL.trans hL)) := by
  have he := Set.Iic_union_Ioc_eq_Iic hRL
  have hU : Iic R ∪ Ioc R L ⊆ Iic ((M : ℝ) + 1) :=
    he.symm ▸ Iic_subset_Iic.mpr hL
  have h := observable_union D (Iic_subset_Iic.mpr (hRL.trans hL))
    (fun _ ht => ht.2.trans hL) hU (Set.Iic_disjoint_Ioc le_rfl)
  simp only [he] at h
  rw [h]
  abel

private theorem sum_observable_Ioc_eq (D : StationaryModel)
    (r : ℕ → ℝ) (hr : Monotone r) (V : ℕ → H D)
    {n m M : ℕ} (hnm : n ≤ m) (hM : r m ≤ (M : ℝ) + 1)
    (hV : ∀ j (hj : j ∈ Finset.Ico n m),
      V j = observable D (Ioc (r j) (r (j + 1))) M
        (fun _ h => (mem_Ioc.mp h).2.trans
          ((hr (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)).trans hM))) :
    ∑ j ∈ Finset.Ico n m, V j =
      observable D (Ioc (r n) (r m)) M (fun _ h => (mem_Ioc.mp h).2.trans hM) := by
  let U (j : ℕ) := observable D (Iic (r (min j m))) M
    (Iic_subset_Iic.mpr ((hr (min_le_right _ _)).trans hM))
  calc
    _ = ∑ j ∈ Finset.Ico n m, (U (j + 1) - U j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjm := (Finset.mem_Ico.mp hj).2
      rw [hV j hj]
      simpa only [U, min_eq_left hjm.le, min_eq_left (Nat.succ_le_of_lt hjm)] using
        observable_Ioc_eq_sub_Iic D (hr (Nat.le_succ j))
          ((hr (Nat.succ_le_of_lt hjm)).trans hM)
    _ = U m - U n := Finset.sum_Ico_sub U hnm
    _ = _ := by
      simpa only [U, min_self, min_eq_left hnm] using
        (observable_Ioc_eq_sub_Iic D (hr hnm) hM).symm

/-- The real cutoff observable on one dyadic interval agrees with the
normalized band used for the opposite-circuit second-moment bound. -/
theorem observable_Ioc_dyadicScale_eq (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (j M : ℕ) (hM : 2 * dyadicScale j ≤ (M : ℝ) + 1) :
    observable D (Ioc (dyadicScale j) (2 * dyadicScale j)) M
        (fun _ h => (mem_Ioc.mp h).2.trans hM) =
      CumulativePhysicalOrthogonality.dyadicObservable D hf j := by
  have hl := translateLp_observable D (I := Ioc (dyadicScale j) (2 * dyadicScale j))
    (fun _ h => (mem_Ioc.mp h).2.trans hM) 0
  have hr := translateLp_fieldObservable D
    (ComponentBandBridge.ComponentNormalized.dyadicNormalizedPhaseField D hf j) 0
  simp only [translateLp_zero] at hl hr
  apply Lp.ext
  filter_upwards [hl, hr] with b hb hc
  calc
    _ = _ := hb
    _ = _ := (congrArg Complex.ofReal
      (value_Ioc_dyadicScale_eq D hf j M hM (0 - phaseAnchor b.2)
        (translate (phaseAnchor b.2) b.1))).trans hc.symm

/-- An interval with dyadic endpoints is the sum of its normalized bands. -/
theorem sum_dyadicObservable_eq_Ioc (D : StationaryModel)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {n m M : ℕ} (hnm : n ≤ m) (hM : dyadicScale m ≤ (M : ℝ) + 1) :
    ∑ j ∈ Finset.Ico n m, CumulativePhysicalOrthogonality.dyadicObservable D hf j =
      observable D (Ioc (dyadicScale n) (dyadicScale m)) M
        (fun _ h => (mem_Ioc.mp h).2.trans hM) := by
  refine sum_observable_Ioc_eq D dyadicScale strictMono_dyadicScale.monotone _ hnm hM ?_
  intro j hj
  have hjm := (Finset.mem_Ico.mp hj).2
  have h := (two_mul_dyadicScale_eq_succ j).le.trans
    ((strictMono_dyadicScale.monotone (Nat.succ_le_of_lt hjm)).trans hM)
  simpa only [two_mul_dyadicScale_eq_succ] using (observable_Ioc_dyadicScale_eq D hf j M h).symm

end
end SquareIce.Analysis.RealRadiusCutoffSpectral

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open Set

theorem preimage_add_two_Iic (L : ℝ) :
    (fun r : ℝ => r + 2) ⁻¹' Iic L = Iic (L - 2) := by
  ext r
  change r + 2 ≤ L ↔ r ≤ L - 2
  constructor <;> intro h <;> linarith

theorem preimage_add_two_Ioc (R L : ℝ) :
    (fun r : ℝ => r + 2) ⁻¹' Ioc R L = Ioc (R - 2) (L - 2) := by
  ext r
  change (R < r + 2 ∧ r + 2 ≤ L) ↔ R - 2 < r ∧ r ≤ L - 2
  exact and_congr sub_lt_iff_lt_add.symm (by constructor <;> intro h <;> linarith)

end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open Set MeasureTheory SquareIce.InfiniteVolume
open PhaseAugmented ComponentBandBridge.RealPlanarRadiusCutoff
open AugmentedCutoffSpectral RealRadiusCutoffSpectral

noncomputable section

/-- The observable selected by the radii of the filled planar components. -/
def planarObservable (D : StationaryModel) (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1)) : H D :=
  observable D ((fun r : ℝ => r + 2) ⁻¹' I) M hI

private theorem observable_eq_of_radiusSet_eq (D : StationaryModel)
    {I J : Set ℝ} {M : ℕ} (h : I = J)
    (hI : I ⊆ Set.Iic ((M : ℝ) + 1)) (hJ : J ⊆ Set.Iic ((M : ℝ) + 1)) :
    observable D I M hI = observable D J M hJ := by
  subst J
  rfl

theorem planarObservable_Iic_eq (D : StationaryModel) (L : ℝ) (M : ℕ)
    (hL : L - 2 ≤ (M : ℝ) + 1) :
    planarObservable D (Set.Iic L) M
      (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hL) =
      observable D (Set.Iic (L - 2)) M (Set.Iic_subset_Iic.mpr hL) :=
  observable_eq_of_radiusSet_eq D (preimage_add_two_Iic L) _ _

theorem planarObservable_Ioc_eq (D : StationaryModel) (R L : ℝ) (M : ℕ)
    (hL : L - 2 ≤ (M : ℝ) + 1) :
    planarObservable D (Set.Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hL) =
      observable D (Set.Ioc (R - 2) (L - 2)) M (fun _ h => h.2.trans hL) :=
  observable_eq_of_radiusSet_eq D (preimage_add_two_Ioc R L) _ _

theorem planarDyadicRadius_preimage_subset (j : ℕ) :
    (fun t : ℝ => t + 2) ⁻¹' Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)) ⊆
      Iic ((⌈(2 : ℝ) ^ (j + 1)⌉₊ : ℝ) + 1) := by
  rw [preimage_add_two_Ioc]
  intro t ht
  exact ht.2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ (j + 1))])

/-- The component field for the planar radius interval `(2^j, 2^(j+1)]`. -/
def planarDyadicObservable (D : StationaryModel) (j : ℕ) : H D :=
  planarObservable D (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) ⌈(2 : ℝ) ^ (j + 1)⌉₊ (planarDyadicRadius_preimage_subset j)

theorem planarObservable_Ioc_eq_sub_Iic (D : StationaryModel)
    {R L : ℝ} {M : ℕ} (hRL : R ≤ L) (hL : L - 2 ≤ (M : ℝ) + 1) :
    planarObservable D (Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hL) =
    planarObservable D (Iic L) M
      (by rw [preimage_add_two_Iic]; exact Iic_subset_Iic.mpr hL) -
    planarObservable D (Iic R) M
      (by rw [preimage_add_two_Iic]
          exact Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hL)) := by
  rw [planarObservable_Ioc_eq D R L M hL, planarObservable_Iic_eq D L M hL,
    planarObservable_Iic_eq D R M ((sub_le_sub_right hRL 2).trans hL)]
  exact observable_Ioc_eq_sub_Iic D (sub_le_sub_right hRL 2) hL

/-- The dyadic sum and the interval cutoff select the same planar components. -/
theorem sum_planarDyadicObservable_eq_Ioc
    (D : StationaryModel) {n m M : ℕ} (hnm : n ≤ m)
    (hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1) :
    ∑ j ∈ Finset.Ico n m, planarDyadicObservable D j =
      planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M
        (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hM) := by
  rw [planarObservable_Ioc_eq D _ _ _ hM]
  have hmono : Monotone (fun j : ℕ => (2 : ℝ) ^ j - 2) :=
    fun _ _ hj => sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hj) 2
  refine sum_observable_Ioc_eq D (fun j => (2 : ℝ) ^ j - 2) hmono _ hnm hM ?_
  intro j hj
  have hc : (2 : ℝ) ^ (j + 1) - 2 ≤ (⌈(2 : ℝ) ^ (j + 1)⌉₊ : ℝ) + 1 :=
    by linarith [Nat.le_ceil ((2 : ℝ) ^ (j + 1))]
  have hM' := (hmono (Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2)).trans hM
  calc
    _ = observable D (Ioc ((2 : ℝ) ^ j - 2) (2 ^ (j + 1) - 2))
        ⌈(2 : ℝ) ^ (j + 1)⌉₊ (fun _ h => (mem_Ioc.mp h).2.trans hc) :=
      planarObservable_Ioc_eq D _ _ _ hc
    _ = _ := observable_eq_of_bounds D _ (fun _ h => (mem_Ioc.mp h).2.trans hM')

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
