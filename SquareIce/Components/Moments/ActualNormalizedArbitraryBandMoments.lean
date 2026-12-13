import SquareIce.Components.Moments.ActualNormalizedHigherBandMoments

/-!
# Higher moments of literal arbitrary-radius bands

The finite marked cylinder for `(R,L]` is the union of the native dyadic
candidate boxes meeting that interval.  The dyadic bands are used only as an
energy cover: the field itself retains the exact radius predicate `(R,L]`.
All marked terms carrying one physical-component sign are grouped before
Khintchine's inequality.  In particular, the enlarged cylinder does not
introduce independent signs for odd-face marks or for separate dyadic levels.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.TorusLimit

noncomputable section

set_option maxHeartbeats 800000

/-- Goodness restricts to every smaller marked cylinder. -/
lemma goodSeeds_mono {s u : Finset OddFaceIndex} (hsu : s ⊆ u)
    {ω : Environment} (hu : GoodSeeds u ω) : GoodSeeds s ω :=
  fun i hi ↦ hu i (hsu hi)

/-- Equality of physical-component indices is equality of the underlying
components, independently of the enclosing cylinder and its goodness proof. -/
lemma physicalComponent_eq_iff {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i j : s) :
    physicalComponent hgood i = physicalComponent hgood j ↔
      complementComponent (normalizedHeight ω) i.1.1 =
        complementComponent (normalizedHeight ω) j.1.1 := by
  constructor
  · intro hij
    have hj : j.1 ∈ physicalComponent hgood j :=
      (SaturatedActualPhase.mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
        (seed_mem_complementComponent _ _)
    rw [← hij] at hj
    exact (SaturatedActualPhase.complementComponent_eq_of_mem
      ((SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hj)).symm
  · intro hij
    apply Finset.ext
    intro k
    unfold physicalComponent
    calc
      k ∈ SaturatedActualPhase.componentSeeds i.1.2 (hgood i.1 i.2) ↔
          k.1 ∈ complementComponent (normalizedHeight ω) i.1.1 :=
        SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) k
      _ ↔ k.1 ∈ complementComponent (normalizedHeight ω) j.1.1 := by rw [hij]
      _ ↔ k ∈ SaturatedActualPhase.componentSeeds j.1.2 (hgood j.1 j.2) :=
        (SaturatedActualPhase.mem_componentSeeds j.1.2 (hgood j.1 j.2) k).symm

/-- The subtype version of `physicalComponent_eq_iff`. -/
lemma componentIndex_eq_iff {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i j : s) :
    componentIndex hgood i = componentIndex hgood j ↔
      complementComponent (normalizedHeight ω) i.1.1 =
        complementComponent (normalizedHeight ω) j.1.1 := by
  rw [Subtype.ext_iff]
  exact physicalComponent_eq_iff hgood i j

/-- Expand the grouped physical quadratic form into marked pairs.  Cross terms
survive exactly when the two marks name the same physical component. -/
lemma componentMoment_eq_markedPairs (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) :
    componentMoment t s hgood x y =
      ∑ i : s, ∑ j : s,
        if componentIndex hgood i = componentIndex hgood j then
          markedTerm t i.1 x ω * markedTerm t j.1 y ω else 0 := by
  classical
  unfold componentMoment componentAmplitude
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.sum_eq_single (componentIndex hgood i)]
  · by_cases hij : componentIndex hgood i = componentIndex hgood j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  · intro c _hc hci
    by_cases hic : componentIndex hgood i = c
    · exact (hci hic.symm).elim
    · simp [hic]
  · simp

/-- **Common-cylinder compatibility.**  Adding good marks outside the native
candidate box does not change the grouped energy.  Any nonzero extra marked
pair would contain an active mark, contradicting the candidate-box hypothesis.
No compatibility of the two sign spaces is assumed: it is proved here. -/
theorem componentMoment_eq_of_subset_of_active_subset
    {s u : Finset OddFaceIndex} (hsu : s ⊆ u) {t : ℝ}
    {ω : Environment} (hu : GoodSeeds u ω) (x : Lattice)
    (hactive : ∀ i ∈ u, RadiusActiveAt t i x ω → i ∈ s) :
    componentMoment t u hu x x =
      componentMoment t s (goodSeeds_mono hsu hu) x x := by
  classical
  let hs := goodSeeds_mono hsu hu
  let Fu : OddFaceIndex → ℝ := fun i ↦ if hi : i ∈ u then
    (∑ j : u, if componentIndex hu (⟨i, hi⟩ : u) = componentIndex hu j then
      markedTerm t i x ω * markedTerm t j.1 x ω else 0) else 0
  let Fs : OddFaceIndex → ℝ := fun i ↦ if hi : i ∈ s then
    (∑ j : s, if componentIndex hs (⟨i, hi⟩ : s) = componentIndex hs j then
      markedTerm t i x ω * markedTerm t j.1 x ω else 0) else 0
  have hrel (i j : OddFaceIndex) (hi : i ∈ s) (hj : j ∈ s) :
      componentIndex hu (⟨i, hsu hi⟩ : u) = componentIndex hu (⟨j, hsu hj⟩ : u) ↔
        componentIndex hs (⟨i, hi⟩ : s) = componentIndex hs (⟨j, hj⟩ : s) := by
    rw [componentIndex_eq_iff, componentIndex_eq_iff]
  have hinner (i : OddFaceIndex) (hi : i ∈ s) : Fu i = Fs i := by
    let Gu : OddFaceIndex → ℝ := fun j ↦ if hj : j ∈ u then
      (if componentIndex hu (⟨i, hsu hi⟩ : u) = componentIndex hu (⟨j, hj⟩ : u) then
        markedTerm t i x ω * markedTerm t j x ω else 0) else 0
    let Gv : OddFaceIndex → ℝ := fun j ↦ if hj : j ∈ s then
      (if componentIndex hs (⟨i, hi⟩ : s) = componentIndex hs (⟨j, hj⟩ : s) then
        markedTerm t i x ω * markedTerm t j x ω else 0) else 0
    have hsub : (∑ j ∈ u, Gu j) = ∑ j ∈ s, Gv j := by
      calc
        (∑ j ∈ u, Gu j) = ∑ j ∈ s, Gu j := by
          symm
          apply Finset.sum_subset hsu
          intro j hju hjs
          have hnj : ¬ RadiusActiveAt t j x ω := fun ha ↦ hjs (hactive j hju ha)
          simp [Gu, markedTerm, hnj]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Gu, Gv, dif_pos (hsu hj), dif_pos hj]
          exact if_congr (hrel i j hi hj) rfl rfl
    simp only [Fu, Fs, dif_pos (hsu hi), dif_pos hi]
    calc
      (∑ j : u, if componentIndex hu (⟨i, hsu hi⟩ : u) = componentIndex hu j then
          markedTerm t i x ω * markedTerm t j.1 x ω else 0) = ∑ j : u, Gu j.1 := by
        apply Finset.sum_congr rfl
        intro j _hj
        simp [Gu, j.2]
      _ = ∑ j ∈ u, Gu j := Finset.sum_coe_sort u Gu
      _ = ∑ j ∈ s, Gv j := hsub
      _ = ∑ j : s, Gv j.1 := (Finset.sum_coe_sort s Gv).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _hj
        simp [Gv, j.2]
  have houter : (∑ i ∈ u, Fu i) = ∑ i ∈ s, Fs i := by
    calc
      (∑ i ∈ u, Fu i) = ∑ i ∈ s, Fu i := by
        symm
        apply Finset.sum_subset hsu
        intro i hiu his
        have hni : ¬ RadiusActiveAt t i x ω := fun ha ↦ his (hactive i hiu ha)
        simp [Fu, hiu, markedTerm, hni]
      _ = _ := Finset.sum_congr rfl (fun i hi ↦ hinner i hi)
  rw [componentMoment_eq_markedPairs, componentMoment_eq_markedPairs]
  change (∑ i : u, _) = ∑ i : s, _
  rw [show (∑ i : u, ∑ j : u,
      if componentIndex hu i = componentIndex hu j then
        markedTerm t i.1 x ω * markedTerm t j.1 x ω else 0) = ∑ i ∈ u, Fu i by
    calc
      _ = ∑ i : u, Fu i.1 := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp [Fu, i.2]
      _ = _ := Finset.sum_coe_sort u Fu]
  rw [show (∑ i : s, ∑ j : s,
      if componentIndex hs i = componentIndex hs j then
        markedTerm t i.1 x ω * markedTerm t j.1 x ω else 0) = ∑ i ∈ s, Fs i by
    calc
      _ = ∑ i : s, Fs i.1 := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp [Fs, i.2]
      _ = _ := Finset.sum_coe_sort s Fs]
  exact houter


/-- Exact activity in an arbitrary real radius interval `(R,L]`. -/
def RadiusActiveBetween (R L : ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
    R < dualRadius (normalizedHeight ω) i.1 hC ∧
    dualRadius (normalizedHeight ω) i.1 hC ≤ L

/-- Source and native forms of arbitrary-interval activity agree. -/
lemma rootedActiveBetween_iff {ω : Environment} (i : OddFaceIndex)
    (x : Lattice) (R L : ℝ) :
    RootedActive (normalizedHeight ω) i.1 x R L ↔
      RadiusActiveBetween R L i x ω := by
  rw [rootedActive_iff]
  rfl

/-- Arbitrary-interval activity depends only on a finite height cylinder. -/
lemma heightLocallyPersistent_radiusActiveBetween (R L : ℝ)
    (i : OddFaceIndex) (x : Lattice) :
    HeightLocallyPersistent (RadiusActiveBetween R L i x) := by
  rintro ω ⟨hC, hp, hl, hu⟩
  let K := finiteCoordinateBound hC
  refine ⟨boxFaces (K + 1), fun η hη ↦ ?_⟩
  have hagree : ∀ z ∈ boxFaces (K + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz ↦ (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt i.1 η := by
    change (complementComponent (normalizedHeight η) i.1).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  have hd := componentData_eq_of_agree_on_box hC hCη hagree
    (containedInBox_finiteCoordinateBound hC) x
  rw [hd.2.1, hd.2.2.2.1]
  exact ⟨hp, hl, hu⟩

lemma measurableSet_radiusActiveBetween (R L : ℝ) (i : OddFaceIndex) (x : Lattice) :
    MeasurableSet {ω | RadiusActiveBetween R L i x ω} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_radiusActiveBetween R L i x)

/-- One unsigned marked contribution in `(R,L]`. -/
noncomputable def markedTermBetween (R L : ℝ) (i : OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  if RadiusActiveBetween R L i x ω then unsignedNormalizedSummand i x ω else 0

/-- The common-cylinder conditional physical-component field for `(R,L]`. -/
noncomputable def conditionalNormalizedBandBetween (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ i : s, markedTermBetween R L i.1 x ω *
    ComponentSigns.spin (ε (componentIndex hgood i))

/-- Its literal actual-sign counterpart, before inserting the actual spins. -/
noncomputable def normalizedBandBetween (R L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if RadiusActiveBetween R L i x ω then normalizedSummand i x ω else 0

lemma measurable_normalizedBandBetween (R L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) : Measurable (normalizedBandBetween R L s x) := by
  apply Finset.measurable_sum
  intro i _hi
  exact Measurable.ite (measurableSet_radiusActiveBetween R L i x)
    (measurable_normalizedSummand i x) measurable_const


/-- The finite marked cylinder for the literal real interval `(R,L]`.  Native
level `j+1` has lower radius `2^j`, hence corresponds to generic band `j`. -/
noncomputable def intervalCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (R L : ℝ) (x : Lattice) : Finset OddFaceIndex :=
  (BandMoments.bandIndices R L).biUnion fun j ↦
    (AEActualBandData.dyadicBand D hfinite (j + 1)).seedBoxCandidates x

lemma dyadicCandidates_subset_intervalCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} {j : ℕ} (hj : j ∈ BandMoments.bandIndices R L) (x : Lattice) :
    (AEActualBandData.dyadicBand D hfinite (j + 1)).seedBoxCandidates x ⊆
      intervalCylinder D hfinite R L x := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨j, hj, hi⟩

lemma ae_goodSeeds_intervalCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (R L : ℝ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, GoodSeeds (intervalCylinder D hfinite R L x) ω :=
  ae_goodSeeds D hfinite _

/-- Every literal interval-active mark appears in one of the intersecting
truncated native bands. -/
lemma exists_dyadicActive_of_between {R L : ℝ} (hR : 1 ≤ R)
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (ha : RadiusActiveBetween R L i x ω) :
    ∃ j ∈ BandMoments.bandIndices R L,
      RadiusActiveAt (dyadicScale (j + 1)) i x ω := by
  obtain ⟨hC, hp, hl, hu⟩ := ha
  obtain ⟨j, hj, hjd⟩ := BandMoments.exists_mem_bandIndices hR ⟨hl, hu⟩
  refine ⟨j, hj, hC, hp, ?_, ?_⟩
  · rw [dyadicScale_succ]
    by_cases hj0 : j = 0
    · subst j
      simpa using hR.trans_lt hl
    · exact (BandMoments.mem_dyadicInterval_of_ne_zero hj0).mp hjd |>.1
  · rw [two_mul_dyadicScale]
    by_cases hj0 : j = 0
    · subst j
      simpa using (BandMoments.mem_dyadicInterval_zero.mp hjd).2
    · exact (BandMoments.mem_dyadicInterval_of_ne_zero hj0).mp hjd |>.2

/-- Consequently every active marked term is confined to the constructed
finite common cylinder. -/
lemma mem_intervalCylinder_of_between (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} (hR : 1 ≤ R) {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (ha : RadiusActiveBetween R L i x ω) :
    i ∈ intervalCylinder D hfinite R L x := by
  obtain ⟨j, hj, hactive⟩ := exists_dyadicActive_of_between hR ha
  exact dyadicCandidates_subset_intervalCylinder D hfinite hj x
    ((AEActualBandData.dyadicBand D hfinite (j + 1)).mem_seedBoxCandidates_of_active hactive)

/-- Two native dyadic activities at one mark and face have the same level. -/
lemma dyadic_level_unique {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    {m n : ℕ} (hm : RadiusActiveAt (dyadicScale m) i x ω)
    (hn : RadiusActiveAt (dyadicScale n) i x ω) : m = n := by
  obtain ⟨hCm, _hpm, hml, hmu⟩ := hm
  obtain ⟨hCn, _hpn, hnl, hnu⟩ := hn
  exact mem_dyadicScale_unique ⟨hml, hmu⟩ ⟨hnl, hnu⟩

/-- Inserting the actual physical spins recovers the literal `(R,L]` cylinder. -/
theorem conditionalNormalizedBandBetween_actualComponentSigns (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    conditionalNormalizedBandBetween R L s hgood x (actualComponentSigns hgood) =
      normalizedBandBetween R L s x ω := by
  classical
  unfold conditionalNormalizedBandBetween normalizedBandBetween markedTermBetween
  rw [← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween R L i x ω
  · simp only [ha, if_true]
    rw [spin_actualComponentSigns_componentIndex]
    unfold unsignedNormalizedSummand normalizedSummand AEActualBandData.saturatedSummand
    ring
  · simp [ha]

/-- One marked term truncated both by `(R,L]` and by native level `j+1`. -/
noncomputable def markedTermTrim (R L t : ℝ) (i : OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  if RadiusActiveBetween R L i x ω then markedTerm t i x ω else 0

/-- Exact finite truncated-dyadic decomposition of one literal interval mark.
Only one level can contribute; boundary-crossing bands are trimmed. -/
theorem sum_markedTermTrim {R L : ℝ} (hR : 1 ≤ R) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    (∑ j ∈ BandMoments.bandIndices R L,
      markedTermTrim R L (dyadicScale (j + 1)) i x ω) =
      markedTermBetween R L i x ω := by
  classical
  by_cases ha : RadiusActiveBetween R L i x ω
  · obtain ⟨j, hj, hja⟩ := exists_dyadicActive_of_between hR ha
    rw [Finset.sum_eq_single j]
    · simp only [markedTermTrim, markedTermBetween, markedTerm, ha, hja, if_true]
    · intro k hk hkj
      have hka : ¬ RadiusActiveAt (dyadicScale (k + 1)) i x ω := by
        intro hka
        exact hkj (Nat.add_right_cancel (dyadic_level_unique hka hja))
      simp only [markedTermTrim, markedTerm, ha, hka, if_true, if_false]
    · intro hnot
      exact (hnot hj).elim
  · simp only [markedTermTrim, markedTermBetween, markedTerm, ha, if_false,
      Finset.sum_const_zero]

/-- Physical-component amplitude of one trimmed native level. -/
noncomputable def componentAmplitudeTrim (R L t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) : ℝ :=
  ∑ i : s, if componentIndex hgood i = c then markedTermTrim R L t i.1 x ω else 0

/-- The signed field of one trimmed native level. -/
noncomputable def conditionalNormalizedBandTrim (R L t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ i : s, markedTermTrim R L t i.1 x ω *
    ComponentSigns.spin (ε (componentIndex hgood i))

/-- Regrouping one trimmed field is ordinary finite addition on the existing
physical-component quotient. -/
theorem conditionalNormalizedBandTrim_eq_componentAmplitudeTrim (R L t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandTrim R L t s hgood x ε =
      ∑ c : physicalComponents s hgood,
        componentAmplitudeTrim R L t s hgood c x * ComponentSigns.spin (ε c) := by
  classical
  unfold conditionalNormalizedBandTrim componentAmplitudeTrim
  calc
    _ = ∑ i : s, ∑ c : physicalComponents s hgood,
          if componentIndex hgood i = c then
            markedTermTrim R L t i.1 x ω * ComponentSigns.spin (ε c) else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_ite_eq]
      simp
    _ = ∑ c : physicalComponents s hgood, ∑ i : s,
          if componentIndex hgood i = c then
            markedTermTrim R L t i.1 x ω * ComponentSigns.spin (ε c) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hic : componentIndex hgood i = c <;> simp [hic]

/-- The literal interval is the sum of its truncated native fields. -/
theorem conditionalNormalizedBandBetween_eq_sum_trim {R L : ℝ} (hR : 1 ≤ R) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween R L s hgood x ε =
      ∑ j ∈ BandMoments.bandIndices R L,
        conditionalNormalizedBandTrim R L (dyadicScale (j + 1)) s hgood x ε := by
  classical
  unfold conditionalNormalizedBandBetween conditionalNormalizedBandTrim
  calc
    _ = ∑ i : s, (∑ j ∈ BandMoments.bandIndices R L,
          markedTermTrim R L (dyadicScale (j + 1)) i.1 x ω) *
        ComponentSigns.spin (ε (componentIndex hgood i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [sum_markedTermTrim hR]
    _ = ∑ i : s, ∑ j ∈ BandMoments.bandIndices R L,
          markedTermTrim R L (dyadicScale (j + 1)) i.1 x ω *
            ComponentSigns.spin (ε (componentIndex hgood i)) := by
      simp_rw [Finset.sum_mul]
    _ = _ := Finset.sum_comm

/-- All trimmed amplitudes carried by one physical component. -/
noncomputable def intervalComponentAmplitude (R L : ℝ) (s : Finset OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds s ω) (c : physicalComponents s hgood) (x : Lattice) : ℝ :=
  ∑ j ∈ BandMoments.bandIndices R L,
    componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x

/-- Grouping the literal interval field on the common physical-component
quotient gives exactly these summed trimmed amplitudes. -/
theorem conditionalNormalizedBandBetween_eq_intervalComponentAmplitude
    {R L : ℝ} (hR : 1 ≤ R) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween R L s hgood x ε =
      ∑ c : physicalComponents s hgood,
        intervalComponentAmplitude R L s hgood c x *
          ComponentSigns.spin (ε c) := by
  classical
  calc
    _ = ∑ j ∈ BandMoments.bandIndices R L,
        conditionalNormalizedBandTrim R L (dyadicScale (j + 1)) s hgood x ε :=
      conditionalNormalizedBandBetween_eq_sum_trim hR s hgood x ε
    _ = ∑ j ∈ BandMoments.bandIndices R L, ∑ c : physicalComponents s hgood,
        componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x *
          ComponentSigns.spin (ε c) := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact conditionalNormalizedBandTrim_eq_componentAmplitudeTrim _ _ _ _ _ _ _
    _ = ∑ c : physicalComponents s hgood, ∑ j ∈ BandMoments.bandIndices R L,
        componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x *
          ComponentSigns.spin (ε c) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [intervalComponentAmplitude, Finset.sum_mul]

/-- The squared exact grouped energy of the literal interval. -/
noncomputable def intervalComponentEnergy (R L : ℝ) (s : Finset OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds s ω) (x : Lattice) : ℝ :=
  ComponentSigns.energy Finset.univ (fun c ↦ intervalComponentAmplitude R L s hgood c x)

/-- Conditional Khintchine on the single common physical-component quotient. -/
theorem expect_conditionalNormalizedBandBetween_pow_two_mul_le
    {R L : ℝ} (hR : 1 ≤ R) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice) (p : ℕ) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBandBetween R L s hgood x ε) ^ (2 * p)) ≤
        (ComponentSigns.oddDF p : ℝ) * intervalComponentEnergy R L s hgood x ^ p := by
  classical
  simp_rw [conditionalNormalizedBandBetween_eq_intervalComponentAmplitude hR]
  exact ComponentSigns.expect_band_univ_pow_two_mul_le
    (fun c ↦ intervalComponentAmplitude R L s hgood c x) p


/-- Interval activity is a property of the physical component, not of its
chosen marked representative. -/
lemma radiusActiveBetween_eq_of_componentIndex_eq {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) {R L : ℝ} {x : Lattice}
    {i j : s} (hij : componentIndex hgood i = componentIndex hgood j) :
    RadiusActiveBetween R L i.1 x ω ↔ RadiusActiveBetween R L j.1 x ω := by
  rw [← rootedActiveBetween_iff, ← rootedActiveBetween_iff]
  exact rootedActive_of_complementComponent_eq
    ((componentIndex_eq_iff hgood i j).mp hij).symm x R L

/-- On one physical component, interval truncation either retains the complete
same-scale amplitude or removes it altogether. -/
lemma componentAmplitudeTrim_eq_if (R L t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) :
    componentAmplitudeTrim R L t s hgood c x =
      if RadiusActiveBetween R L (componentRepresentative hgood c).1 x ω then
        componentAmplitude t s hgood c x else 0 := by
  classical
  let r := componentRepresentative hgood c
  have hr : componentIndex hgood r = c := by
    apply Subtype.ext
    exact physicalComponent_componentRepresentative hgood c
  by_cases ha : RadiusActiveBetween R L r.1 x ω
  · rw [if_pos ha]
    unfold componentAmplitudeTrim componentAmplitude
    apply Finset.sum_congr rfl
    intro i _hi
    by_cases hic : componentIndex hgood i = c
    · have hia : RadiusActiveBetween R L i.1 x ω :=
        (radiusActiveBetween_eq_of_componentIndex_eq hgood (x := x)
          (hr.trans hic.symm)).mp ha
      simp [hic, markedTermTrim, hia]
    · simp [hic]
  · rw [if_neg ha]
    unfold componentAmplitudeTrim
    apply Finset.sum_eq_zero
    intro i _hi
    by_cases hic : componentIndex hgood i = c
    · have hia : ¬ RadiusActiveBetween R L i.1 x ω := by
        intro hia
        exact ha ((radiusActiveBetween_eq_of_componentIndex_eq hgood (x := x)
          (hr.trans hic.symm)).mpr hia)
      simp [hic, markedTermTrim, hia]
    · simp [hic]

lemma componentAmplitudeTrim_sq_le (R L t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) :
    (componentAmplitudeTrim R L t s hgood c x) ^ 2 ≤
      (componentAmplitude t s hgood c x) ^ 2 := by
  rw [componentAmplitudeTrim_eq_if]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (componentAmplitude t s hgood c x)

/-- Different native levels have zero amplitude cross-product on every one
physical component.  This is the deterministic reason components are counted
only once across the finite band decomposition. -/
lemma componentAmplitudeTrim_mul_of_ne {m n : ℕ} (hmn : m ≠ n)
    (R L : ℝ) (s : Finset OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds s ω) (c : physicalComponents s hgood) (x : Lattice) :
    componentAmplitudeTrim R L (dyadicScale (m + 1)) s hgood c x *
      componentAmplitudeTrim R L (dyadicScale (n + 1)) s hgood c x = 0 := by
  classical
  unfold componentAmplitudeTrim
  simp_rw [Finset.sum_mul_sum]
  apply Finset.sum_eq_zero
  intro i _hi
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hi : RadiusActiveAt (dyadicScale (m + 1)) i.1 x ω
  · by_cases hj : RadiusActiveAt (dyadicScale (n + 1)) j.1 x ω
    · by_cases hic : componentIndex hgood i = c
      · by_cases hjc : componentIndex hgood j = c
        · exfalso
          have hne : m + 1 ≠ n + 1 := by omega
          have hc := physicalComponent_ne_of_dyadic_active hgood hne i j x x hi hj
          apply hc
          exact (congrArg Subtype.val hic).trans (congrArg Subtype.val hjc).symm
        · simp [hjc]
      · simp [hic]
    · simp only [markedTermTrim, markedTerm, hj, if_false, ite_self, mul_zero]
  · simp only [markedTermTrim, markedTerm, hi, if_false, ite_self, zero_mul]

lemma intervalComponentAmplitude_sq (R L : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) :
    (intervalComponentAmplitude R L s hgood c x) ^ 2 =
      ∑ j ∈ BandMoments.bandIndices R L,
        (componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x) ^ 2 := by
  classical
  rw [pow_two, intervalComponentAmplitude, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single j]
  · exact (pow_two _).symm
  · intro k hk hkj
    exact componentAmplitudeTrim_mul_of_ne (by omega) R L s hgood c x
  · intro hnot
    exact (hnot hj).elim

/-- Exact additivity of grouped energy across the truncated native bands. -/
theorem intervalComponentEnergy_eq_sum_trim (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    intervalComponentEnergy R L s hgood x =
      ∑ j ∈ BandMoments.bandIndices R L, ∑ c : physicalComponents s hgood,
        (componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x) ^ 2 := by
  classical
  unfold intervalComponentEnergy ComponentSigns.energy
  calc
    _ = ∑ c ∈ (Finset.univ : Finset (physicalComponents s hgood)),
        ∑ j ∈ BandMoments.bandIndices R L,
          (componentAmplitudeTrim R L (dyadicScale (j + 1)) s hgood c x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c _hc
      exact intervalComponentAmplitude_sq R L s hgood c x
    _ = _ := Finset.sum_comm

/-- The exact trimmed energy sum is dominated by the full same-scale grouped
energies on the *same* enlarged cylinder. -/
theorem intervalComponentEnergy_le_sum_componentMoment (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    intervalComponentEnergy R L s hgood x ≤
      ∑ j ∈ BandMoments.bandIndices R L,
        componentMoment (dyadicScale (j + 1)) s hgood x x := by
  classical
  rw [intervalComponentEnergy_eq_sum_trim]
  apply Finset.sum_le_sum
  intro j _hj
  unfold componentMoment
  apply Finset.sum_le_sum
  intro c _hc
  simpa only [pow_two] using componentAmplitudeTrim_sq_le R L
    (dyadicScale (j + 1)) s hgood c x

/-- Enlarging the lower cutoff can only remove rooted active classes. -/
lemma rootedShellEnergy_mono_left (h : Lattice → ℤ) (r : Finset Lattice)
    (x : Lattice) (R₀ R₁ L : ℝ) (hR : R₀ ≤ R₁) :
    rootedShellEnergy h r x R₁ L ≤ rootedShellEnergy h r x R₀ L := by
  classical
  unfold rootedShellEnergy
  apply Finset.sum_le_sum
  intro c _hc
  by_cases ha : RootedClassActive h r c x R₁ L
  · have ha₀ : RootedClassActive h r c x R₀ L := by
      obtain ⟨hp, hl, hu⟩ := ha
      exact ⟨hp, (ENNReal.ofReal_le_ofReal hR).trans_lt hl, hu⟩
    rw [if_pos ha, if_pos ha₀]
  · rw [if_neg ha]
    split_ifs <;> positivity

/-- Common-cylinder/source-energy comparison at one generic dyadic index. -/
theorem componentMoment_intervalCylinder_le_sourceDyadicEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} {j : ℕ} (hj : j ∈ BandMoments.bandIndices R L)
    (x : Lattice) {ω : Environment}
    (hgood : GoodSeeds (intervalCylinder D hfinite R L x) ω) :
    componentMoment (dyadicScale (j + 1))
        (intervalCylinder D hfinite R L x) hgood x x ≤
      sourceDyadicEnergy (normalizedHeight ω) x j := by
  classical
  let n := j + 1
  let u := intervalCylinder D hfinite R L x
  let s := commonDyadicCylinder D hfinite n n x x
  have hs : s ⊆ u := by
    intro i hi
    have hi' : i ∈ (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x := by
      simpa only [s, commonDyadicCylinder, Finset.mem_union, or_self] using hi
    exact dyadicCandidates_subset_intervalCylinder D hfinite hj x hi'
  have hactive : ∀ i ∈ u, RadiusActiveAt (dyadicScale n) i x ω → i ∈ s := by
    intro i _hi ha
    have hmem := (AEActualBandData.dyadicBand D hfinite n).mem_seedBoxCandidates_of_active ha
    change i ∈ (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ∪
      (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x
    exact Finset.mem_union_left _ hmem
  have hsg : GoodSeeds s ω := goodSeeds_mono hs hgood
  rw [componentMoment_eq_of_subset_of_active_subset hs hgood x hactive]
  cases j with
  | zero =>
      have hn : n = 1 := by simp [n]
      subst n
      have himage : s.image (fun i : OddFaceIndex ↦ i.1) =
          rootedSeedCandidates x 2 := by
        rw [show s = (AEActualBandData.dyadicBand D hfinite 1).seedBoxCandidates x by
          simp [s, commonDyadicCylinder]]
        simpa using image_dyadicCandidates_eq_rooted D hfinite 1 x
      have hr : rootedSeedCandidates x 2 =
          rootedSeedCandidates x (2 * dyadicScale 1) := by
        rw [two_mul_dyadicScale]
        norm_num
      rw [componentMoment_eq_rootedShellEnergy himage hr hsg]
      calc
        rootedShellEnergy (normalizedHeight ω) (rootedSeedCandidates x 2) x
            (dyadicScale 1) (2 * dyadicScale 1) ≤
            rootedShellEnergy (normalizedHeight ω) (rootedSeedCandidates x 2) x 0
              (2 * dyadicScale 1) := by
          apply rootedShellEnergy_mono_left
          exact (dyadicScale_pos 1).le
        _ = sourceDyadicEnergy (normalizedHeight ω) x 0 := by
          rw [two_mul_dyadicScale]
          norm_num [sourceDyadicEnergy_zero]
  | succ k =>
      have heq := physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ
        D hfinite k x hsg
      rw [physicalSameScaleMoment_of_good D hfinite (k + 2) x x hsg] at heq
      exact heq.le

/-- Finite-cardinality power bound for the literal interval energy. -/
theorem intervalComponentEnergy_pow_le (R L : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    {p : ℕ} (hp : 1 ≤ p) :
    intervalComponentEnergy R L s hgood x ^ p ≤
      ((BandMoments.bandIndices R L).card : ℝ) ^ (p - 1) *
        ∑ j ∈ BandMoments.bandIndices R L,
          (componentMoment (dyadicScale (j + 1)) s hgood x x) ^ p := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hE : 0 ≤ intervalComponentEnergy R L s hgood x := by
    unfold intervalComponentEnergy ComponentSigns.energy
    positivity
  calc
    intervalComponentEnergy R L s hgood x ^ (q + 1) ≤
        (∑ j ∈ BandMoments.bandIndices R L,
          componentMoment (dyadicScale (j + 1)) s hgood x x) ^ (q + 1) :=
      pow_le_pow_left₀ hE (intervalComponentEnergy_le_sum_componentMoment R L s hgood x) (q + 1)
    _ ≤ ((BandMoments.bandIndices R L).card : ℝ) ^ q *
        ∑ j ∈ BandMoments.bandIndices R L,
          (componentMoment (dyadicScale (j + 1)) s hgood x x) ^ (q + 1) := by
      apply pow_sum_le_card_mul_sum_pow
      intro j _hj
      exact componentMoment_self_nonneg _ _ _ _
    _ = _ := by simp

/-- The interval energy power is bounded by source-energy powers on the good
common cylinder. -/
theorem intervalComponentEnergy_pow_le_source (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (R L : ℝ) (x : Lattice) {ω : Environment}
    (hgood : GoodSeeds (intervalCylinder D hfinite R L x) ω)
    {p : ℕ} (hp : 1 ≤ p) :
    intervalComponentEnergy R L (intervalCylinder D hfinite R L x) hgood x ^ p ≤
      ((BandMoments.bandIndices R L).card : ℝ) ^ (p - 1) *
        ∑ j ∈ BandMoments.bandIndices R L,
          (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p := by
  refine (intervalComponentEnergy_pow_le R L _ hgood x hp).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (componentMoment_self_nonneg _ _ _ _)
    (componentMoment_intervalCylinder_le_sourceDyadicEnergy D hfinite hj x hgood) p

/-- The sharp potential bound controls the inverse-multiplicity marked term. -/
lemma abs_unsignedNormalizedSummand_le_two_of_finite {ω : Environment}
    (i : OddFaceIndex) (hC : FiniteComponentAt i.1 ω) (x : Lattice) :
    |unsignedNormalizedSummand i x ω| ≤ 2 := by
  have hmpos := componentMultiplicity_pos hC
  have hmone : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω) i.1 : ℝ) := by
    exact_mod_cast hmpos
  have hpZ := abs_componentPotentialOrZero_le_two (normalizedHeight ω) i.2 x
  have hp : |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| ≤ 2 := by
    exact_mod_cast hpZ
  unfold unsignedNormalizedSummand
  rw [abs_mul, abs_inv, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω) i.1 : ℝ))]
  calc
    (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
        |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| ≤ 1 * 2 := by
      apply mul_le_mul
      · exact (inv_le_one₀ (by positivity)).mpr hmone
      · exact hp
      · exact abs_nonneg _
      · norm_num
    _ = 2 := by norm_num

lemma abs_normalizedSummand_le_two_of_finite {ω : Environment}
    (i : OddFaceIndex) (hC : FiniteComponentAt i.1 ω) (x : Lattice) :
    |normalizedSummand i x ω| ≤ 2 := by
  have hs : |(oddSpin (normalizedHeight ω) i.1 : ℝ)| = 1 := by
    rcases oddSpin_eq_or (normalizedHeight ω) i.1 with hs | hs <;> simp [hs]
  have heq : normalizedSummand i x ω =
      (oddSpin (normalizedHeight ω) i.1 : ℝ) * unsignedNormalizedSummand i x ω := by
    unfold normalizedSummand unsignedNormalizedSummand AEActualBandData.saturatedSummand
    ring
  rw [heq, abs_mul, hs, one_mul]
  exact abs_unsignedNormalizedSummand_le_two_of_finite i hC x

lemma abs_conditionalNormalizedBandBetween_le (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    |conditionalNormalizedBandBetween R L s hgood x ε| ≤ 2 * (s.card : ℝ) := by
  classical
  calc
    |conditionalNormalizedBandBetween R L s hgood x ε| ≤
        ∑ i : s, |markedTermBetween R L i.1 x ω *
          ComponentSigns.spin (ε (componentIndex hgood i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : s, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases ha : RadiusActiveBetween R L i.1 x ω
      · have ha' := ha
        obtain ⟨hC, _hp, _hl, _hu⟩ := ha'
        simp only [markedTermBetween, if_pos ha, abs_mul, ComponentSigns.spin_abs, mul_one]
        exact abs_unsignedNormalizedSummand_le_two_of_finite i.1 hC x
      · simp [markedTermBetween, ha]
    _ = 2 * (s.card : ℝ) := by simp [mul_comm]

lemma abs_normalizedBandBetween_le (R L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    |normalizedBandBetween R L s x ω| ≤ 2 * (s.card : ℝ) := by
  classical
  calc
    |normalizedBandBetween R L s x ω| ≤
        ∑ i ∈ s, |if RadiusActiveBetween R L i x ω then normalizedSummand i x ω else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      by_cases ha : RadiusActiveBetween R L i x ω
      · have ha' := ha
        obtain ⟨hC, _hp, _hl, _hu⟩ := ha'
        simp only [if_pos ha]
        exact abs_normalizedSummand_le_two_of_finite i hC x
      · simp [ha]
    _ = 2 * (s.card : ℝ) := by simp [mul_comm]

lemma integrable_normalizedBandBetween_pow_two_mul (D : StationaryModel)
    (R L : ℝ) (s : Finset OddFaceIndex) (x : Lattice) (p : ℕ) :
    Integrable (fun ω ↦ (normalizedBandBetween R L s x ω) ^ (2 * p)) D.π := by
  apply Integrable.of_bound
    ((measurable_normalizedBandBetween R L s x).pow_const
      (2 * p)).aestronglyMeasurable ((2 * (s.card : ℝ)) ^ (2 * p))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)]
  simpa only [BandMoments.abs_pow_two_mul] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_normalizedBandBetween_le R L s x ω) (2 * p)

end
end SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments

namespace SquareIce.ComponentBandBridge.O1O3CoherentBatch

open Components InfiniteVolume CompatibleO1
open CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open ComponentNormalized ComponentConditionalOrthogonality
open ActualNormalizedArbitraryBandMoments ActualNormalizedHigherBandMoments
open SquareIce.TorusLimit

/-- An arbitrary-radius active component is determined by the selected field. -/
theorem radiusActiveBetween_iff_of_selectedField_eq
    {ω η : Environment} (hgeom : selectedField ω = selectedField η)
    {s : Finset OddFaceIndex} (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (R L : ℝ) (i : s) (x : Lattice) :
    RadiusActiveBetween R L i.1 x ω ↔ RadiusActiveBetween R L i.1 x η := by
  have hp := componentPotential_eq_of_selectedField_eq hgeom i.1.1
    (hω i.1 i.2) (hη i.1 i.2)
  have hr := dualRadius_eq_of_selectedField_eq hgeom i.1.1
    (hω i.1 i.2) (hη i.1 i.2)
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hη i.1 i.2, ?_⟩
    rw [← hp, ← hr]
    exact h
  · rintro ⟨_, h⟩
    refine ⟨hω i.1 i.2, ?_⟩
    rw [hp, hr]
    exact h

/-- The conditional interval sum depends on the selected field and the signs. -/
theorem selectedFieldCoherent_conditionalNormalizedBandBetween
    (R L : ℝ) (s : Finset OddFaceIndex) (x : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) =>
      conditionalNormalizedBandBetween R L s h x) := by
  intro ω η hω hη hgeom ε
  unfold conditionalNormalizedBandBetween markedTermBetween
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween R L i.1 x ω
  · have ha' := (radiusActiveBetween_iff_of_selectedField_eq hgeom hω hη R L i x).mp ha
    simp only [ha, ha', if_true]
    rw [unsignedNormalizedSummand_eq_of_selectedField_eq hgeom hω hη i x,
      transportSigns_componentIndex hgeom hω hη ε i]
  · have ha' := (radiusActiveBetween_iff_of_selectedField_eq hgeom hω hη R L i x).not.mp ha
    simp [ha, ha']

theorem integral_normalizedBandBetween_le_of_source_bound_coherent_ae
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} (hR : 1 ≤ R) {p : ℕ} (hp : 1 ≤ p) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) y j) ^ p ∂D.π) ≤ Cs) :
    0 ≤ (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) * Cs * (BandMoments.bandJ R L : ℝ) ^ p := by
  classical
  let A := BandMoments.bandIndices R L
  let s := intervalCylinder D hfinite R L x
  let C := (ComponentSigns.oddDF p : ℝ) * (A.card : ℝ) ^ (p - 1)
  let G : Environment → ℝ := fun ω ↦ C *
    ∑ j ∈ A, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p
  let F : SelectedSignObservable s (2 * (s.card : ℝ)) := {
    apply h := conditionalNormalizedBandBetween R L s h x
    bounded h ε := abs_conditionalNormalizedBandBetween_le R L s h x ε
    coherent := selectedFieldCoherent_conditionalNormalizedBandBetween R L s x }
  have hi (j : ℕ) (_hj : j ∈ A) : Integrable (fun ω =>
      (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π :=
    O1AECount.integrable_sourceDyadicEnergy_pow D E hcross x j p
  have hG : Integrable G D.π := (integrable_finsetSum _ hi).const_mul C
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨integral_nonneg (fun ω => Even.pow_nonneg ⟨p, by omega⟩ _), ?_⟩
  calc
    _ ≤ ∫ ω, G ω ∂D.π := by
      refine integral_evenMoment_le_of_conditional_bound S
        (ae_goodSeeds_intervalCylinder D hfinite R L x) F p
        (measurable_normalizedBandBetween R L s x) hG ?_ ?_
      · intro ω h
        exact conditionalNormalizedBandBetween_actualComponentSigns R L s h x
      · intro ω h
        have hk := expect_conditionalNormalizedBandBetween_pow_two_mul_le
          (R := R) (L := L) hR s h x p
        have he := intervalComponentEnergy_pow_le_source D hfinite R L x h hp
        have hm := mul_le_mul_of_nonneg_left he
          (by positivity : (0 : ℝ) ≤ (ComponentSigns.oddDF p : ℝ))
        exact hk.trans (by simpa only [G, C, A, mul_assoc] using hm)
    _ = C * ∑ j ∈ A, ∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π := by
      dsimp only [G]
      rw [integral_const_mul, integral_finsetSum _ hi]
    _ ≤ C * ∑ _j ∈ A, Cs := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum (fun j _hj ↦ hsource x j)
    _ = (ComponentSigns.oddDF p : ℝ) * Cs * (A.card : ℝ) ^ p := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp only [C]
      have hpow : (A.card : ℝ) ^ p = (A.card : ℝ) ^ (p - 1) * A.card := by
        calc
          _ = (A.card : ℝ) ^ ((p - 1) + 1) := by congr 1; omega
          _ = _ := pow_succ _ _
      rw [hpow]
      ring
    _ ≤ (ComponentSigns.oddDF p : ℝ) * Cs * (BandMoments.bandJ R L : ℝ) ^ p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity) _ p
      exact_mod_cast BandMoments.card_bandIndices_le_bandJ (R := R) (L := L) hR

end SquareIce.ComponentBandBridge.O1O3CoherentBatch

namespace SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.TorusLimit

noncomputable section

/-- Transport common-cylinder Khintchine through E3 and integrate against a
uniform bound on the literal source-energy moments. -/
theorem integral_normalizedBandBetween_le_of_source_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} (hR : 1 ≤ R) {p : ℕ} (hp : 1 ≤ p) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) y j) ^ p ∂D.π) ≤ Cs) :
    0 ≤ (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ∧
    (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D hfinite R L x) x ω) ^ (2 * p) ∂D.π) ≤
      (ComponentSigns.oddDF p : ℝ) * Cs * (BandMoments.bandJ R L : ℝ) ^ p := by
  exact O1O3CoherentBatch.integral_normalizedBandBetween_le_of_source_bound_coherent_ae
    D E (fun y t ht => ae_of_all _ fun ω => hcross ω y t ht)
    (CompatibleO1.CoherentConsumer.CoherentE3Input.of_legacy S)
    hfinite hR hp x Cs hCs hsource

/-- **Actual arbitrary-band higher moments.**  On one supplied finite-component
field, the literal `(R,L]` cylinder has the logarithmic even-moment estimate
with a level-independent E5 source-energy constant. -/
theorem exists_uniform_normalizedBandBetween_moment_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (R L : ℝ), 1 ≤ R → ∀ (x : Lattice),
      0 ≤ (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω) ^
          (2 * p) ∂D.π) ∧
      (∫ ω, (normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω) ^
          (2 * p) ∂D.π) ≤ Cp * (BandMoments.bandJ R L : ℝ) ^ p := by
  obtain ⟨Cs, hCs, hsource⟩ := exists_uniform_sourceDyadicEnergy_momentBound D E hcross p
  let hfinite := actualOddFiniteField D E hradius
  refine ⟨(ComponentSigns.oddDF p : ℝ) * Cs,
    mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos p) hCs,
    fun R L hR x ↦ integral_normalizedBandBetween_le_of_source_bound
      D E hcross S hfinite hR hp x Cs hCs.le (fun y j ↦ hsource y j)⟩

/-- Enlarging the good marked cylinder cannot change the literal interval
field: every omitted active mark would already lie in the constructed common
candidate cylinder. -/
theorem normalizedBandBetween_eq_of_subset (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R L : ℝ} (hR : 1 ≤ R) (x : Lattice) {s : Finset OddFaceIndex}
    (hs : intervalCylinder D hfinite R L x ⊆ s) (ω : Environment) :
    normalizedBandBetween R L (intervalCylinder D hfinite R L x) x ω =
      normalizedBandBetween R L s x ω := by
  classical
  unfold normalizedBandBetween
  apply Finset.sum_subset hs
  intro i _hi his
  rw [if_neg]
  intro ha
  exact his (mem_intervalCylinder_of_between D hfinite hR ha)

/-- The unsigned version of a retained literal interval summand is nonzero. -/
lemma unsignedNormalizedSummand_ne_zero_of_radiusActiveBetween {R L : ℝ}
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (ha : RadiusActiveBetween R L i x ω) : unsignedNormalizedSummand i x ω ≠ 0 := by
  obtain ⟨hC, hp, _hl, _hu⟩ := ha
  have hmpos := componentMultiplicity_pos hC
  have hm : (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos))
  apply mul_ne_zero hm
  rw [componentPotentialOrZero_of_finite hC]
  exact_mod_cast hp

/-- A retained literal interval summand is nonzero. -/
lemma normalizedSummand_ne_zero_of_radiusActiveBetween {R L : ℝ}
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (ha : RadiusActiveBetween R L i x ω) : normalizedSummand i x ω ≠ 0 := by
  obtain ⟨hC, hp, _hl, _hu⟩ := ha
  have hmpos := componentMultiplicity_pos hC
  have hm : (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos))
  apply mul_ne_zero hm
  unfold AEActualBandData.saturatedSummand
  rw [componentPotentialOrZero_of_finite hC]
  rcases oddSpin_eq_or (normalizedHeight ω) i.1 with hs | hs <;> simp [hs, hp]

/-- Absolute-value form of the actual estimate, suitable for the manuscript's
moment notation. -/
theorem exists_uniform_normalizedBandBetween_abs_moment_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (p : ℕ) (hp : 1 ≤ p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (R L : ℝ), 1 ≤ R → ∀ (x : Lattice),
      0 ≤ (∫ ω, |normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω| ^
          (2 * p) ∂D.π) ∧
      (∫ ω, |normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω| ^
          (2 * p) ∂D.π) ≤ Cp * (BandMoments.bandJ R L : ℝ) ^ p := by
  simpa only [BandMoments.abs_pow_two_mul] using
    (exists_uniform_normalizedBandBetween_moment_bound D E hradius hcross S p hp)

end
end SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
