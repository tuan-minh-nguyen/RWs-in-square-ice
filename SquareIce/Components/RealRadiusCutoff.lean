import SquareIce.Components.ComponentNormalizedSaturatedBand

/-!
# Normalized fields selected by their actual component radius

A radius set selects an entire physical component. In the sum over its odd
faces, inverse cardinality gives one copy of its signed potential. Every
active term lies in a finite box whenever the radius set is bounded above.
-/

open scoped BigOperators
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
