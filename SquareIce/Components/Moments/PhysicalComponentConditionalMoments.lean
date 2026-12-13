import SquareIce.Components.Signs.CoherentComponentSigns
import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics

/-!
# Same-scale moments on varying physical component partitions

The inverse-multiplicity marked band is a sum over odd-face marks, but its
conditional signs are indexed by physical components.  This file collapses
the marked sum before computing a same-scale second moment.  Thus all marks
of one component contribute coherently, while distinct physical components
have orthogonal fair signs.  The formula holds at two arbitrary faces.

Under the explicitly cited `E3PhysicalComponentSignInput`, the same formula
transports to set integrals of the literal native dyadic band against every
selected-field measurable event.  No independent marked-seed law, qadd
statement, spectral measure, or principal O1 target is asserted.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality

noncomputable section

/-- The unsigned contribution of one odd-face mark in a radius band. -/
noncomputable def markedTerm (t : ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : ℝ :=
  if RadiusActiveAt t i x ω then unsignedNormalizedSummand i x ω else 0


private lemma measurable_unsignedNormalizedSummand (i : OddFaceIndex) (x : Lattice) :
    Measurable (fun ω => unsignedNormalizedSummand i x ω) := by
  have hm : Measurable (fun ω => (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)) :=
    Nat.cast_continuous.measurable.comp (measurable_componentMultiplicity i.1)
  have hp : Measurable (fun ω : Environment =>
      (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_componentPotentialOrZero i.1 x)
  exact hm.inv.mul hp

/-- All marked contributions carrying one physical-component sign. -/
noncomputable def componentAmplitude (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) : ℝ :=
  ∑ i : s, if componentIndex hgood i = c then markedTerm t i.1 x ω else 0

/-- The exact physical-component quadratic form of a marked radius band. -/
noncomputable def componentMoment (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) : ℝ :=
  ∑ c : physicalComponents s hgood,
    componentAmplitude t s hgood c x * componentAmplitude t s hgood c y

private lemma conditionalNormalizedBand_eq_markedTerm (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBand t s hgood x ε =
      ∑ i : s, markedTerm t i.1 x ω *
        ComponentSigns.spin (ε (componentIndex hgood i)) := by
  classical
  unfold conditionalNormalizedBand markedTerm
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : RadiusActiveAt t i.1 x ω <;> simp [hi]

/-- The marked band is the signed sum of its physical-component amplitudes.
This identity is the multiplicity step that independent marked signs would
miss. -/
theorem conditionalNormalizedBand_eq_componentAmplitude (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBand t s hgood x ε =
      ∑ c : physicalComponents s hgood,
        componentAmplitude t s hgood c x * ComponentSigns.spin (ε c) := by
  classical
  rw [conditionalNormalizedBand_eq_markedTerm]
  calc
    (∑ i : s, markedTerm t i.1 x ω *
        ComponentSigns.spin (ε (componentIndex hgood i))) =
        ∑ i : s, ∑ c : physicalComponents s hgood,
          if componentIndex hgood i = c then
            markedTerm t i.1 x ω * ComponentSigns.spin (ε c) else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    _ = ∑ c : physicalComponents s hgood, ∑ i : s,
          if componentIndex hgood i = c then
            markedTerm t i.1 x ω * ComponentSigns.spin (ε c) else 0 :=
      Finset.sum_comm
    _ = ∑ c : physicalComponents s hgood,
        componentAmplitude t s hgood c x * ComponentSigns.spin (ε c) := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [componentAmplitude, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hic : componentIndex hgood i = c <;> simp [hic]

/-- Exact same-scale conditional product moment.  Cross terms survive only
inside one physical component; there they have coefficient one. -/
theorem expect_conditionalNormalizedBand_mul (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε *
        conditionalNormalizedBand t s hgood y ε) =
      componentMoment t s hgood x y := by
  classical
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude]
  simpa only [componentMoment, Finset.univ_inter, Finset.sum_const_zero,
    ComponentSigns.band] using
    (ComponentSigns.expect_band_mul
      (Finset.univ : Finset (physicalComponents s hgood)) Finset.univ
      (fun c => componentAmplitude t s hgood c x)
      (fun c => componentAmplitude t s hgood c y))

private lemma expect_conditionalNormalizedBand_mul_markedPairs (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε *
        conditionalNormalizedBand t s hgood y ε) =
      ∑ i : s, ∑ j : s,
        if componentIndex hgood i = componentIndex hgood j then
          markedTerm t i.1 x ω * markedTerm t j.1 y ω else 0 := by
  classical
  simp_rw [conditionalNormalizedBand_eq_markedTerm]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _hj
  calc
    (𝔼 ε : physicalComponents s hgood → Bool,
        markedTerm t i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i)) *
          (markedTerm t j.1 y ω * ComponentSigns.spin (ε (componentIndex hgood j)))) =
        markedTerm t i.1 x ω * markedTerm t j.1 y ω *
          (𝔼 ε : physicalComponents s hgood → Bool,
            ComponentSigns.spin (ε (componentIndex hgood i)) *
              ComponentSigns.spin (ε (componentIndex hgood j))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro ε _hε
      ring
    _ = markedTerm t i.1 x ω * markedTerm t j.1 y ω *
        (if componentIndex hgood i = componentIndex hgood j then 1 else 0) := by
      rw [ComponentSigns.expect_spin_pair]
    _ = if componentIndex hgood i = componentIndex hgood j then
        markedTerm t i.1 x ω * markedTerm t j.1 y ω else 0 := by
      by_cases hij : componentIndex hgood i = componentIndex hgood j <;> simp [hij]

/-- The conditional second moment is the sum of squared physical-component
amplitudes, not the sum of marked-seed squares. -/
theorem expect_conditionalNormalizedBand_sq (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand t s hgood x ε) ^ 2) =
      ∑ c : physicalComponents s hgood,
        (componentAmplitude t s hgood c x) ^ 2 := by
  simpa only [pow_two, componentMoment] using
    (expect_conditionalNormalizedBand_mul t s hgood x x)

lemma componentMoment_self_nonneg (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice) :
    0 ≤ componentMoment t s hgood x x := by
  unfold componentMoment
  apply Finset.sum_nonneg
  intro c _hc
  exact mul_self_nonneg _



/-- A cylinder contained in one physical component has coherent, not
independent, marked signs.  Every marked term is therefore added before the
conditional square; this includes arbitrarily many active marks. -/
theorem expect_conditionalNormalizedBand_sq_of_sameComponent (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (i₀ : s) (hsame : ∀ i : s,
      physicalComponent hgood i = physicalComponent hgood i₀) (x : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand t s hgood x ε) ^ 2) =
      (∑ i : s, markedTerm t i.1 x ω) ^ 2 := by
  classical
  rw [expect_conditionalNormalizedBand_sq]
  have hindex (i : s) : componentIndex hgood i = componentIndex hgood i₀ :=
    Subtype.ext (hsame i)
  have hzero (c : physicalComponents s hgood)
      (hc : c ≠ componentIndex hgood i₀) :
      componentAmplitude t s hgood c x = 0 := by
    unfold componentAmplitude
    apply Finset.sum_eq_zero
    intro i _hi
    rw [if_neg]
    intro hic
    exact hc (hic.symm.trans (hindex i))
  calc
    (∑ c : physicalComponents s hgood,
        (componentAmplitude t s hgood c x) ^ 2) =
        (componentAmplitude t s hgood (componentIndex hgood i₀) x) ^ 2 := by
      apply Finset.sum_eq_single (s := Finset.univ) (componentIndex hgood i₀)
      · intro c _hc hc
        rw [hzero c hc]
        norm_num
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    _ = (∑ i : s, markedTerm t i.1 x ω) ^ 2 := by
      congr 1
      unfold componentAmplitude
      apply Finset.sum_congr rfl
      intro i _hi
      rw [if_pos (hindex i)]


private lemma componentSeeds_eq_of_component_eq {h : Lattice → ℤ} {seed v : Lattice}
    (hseed : OddFace seed) (hv : OddFace v)
    (hc : complementComponent h seed = complementComponent h v)
    (hCs : (complementComponent h seed).Finite)
    (hCv : (complementComponent h v).Finite) :
    SaturatedActualPhase.componentSeeds hseed hCs =
      SaturatedActualPhase.componentSeeds hv hCv := by
  apply Finset.ext
  intro k
  rw [SaturatedActualPhase.mem_componentSeeds,
    SaturatedActualPhase.mem_componentSeeds]
  rw [hc]

private lemma componentIndex_eq_iff_complementComponent_eq
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (i j : s) :
    componentIndex hgood i = componentIndex hgood j ↔
      complementComponent (normalizedHeight ω) i.1.1 =
        complementComponent (normalizedHeight ω) j.1.1 := by
  constructor
  · intro hij
    have hc : physicalComponent hgood i = physicalComponent hgood j :=
      congrArg Subtype.val hij
    have hown : j.1 ∈ physicalComponent hgood j :=
      (SaturatedActualPhase.mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
        (seed_mem_complementComponent _ _)
    rw [← hc] at hown
    have hmem : j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 :=
      (SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hown
    exact (SaturatedActualPhase.complementComponent_eq_of_mem hmem).symm
  · intro hc
    apply Subtype.ext
    change SaturatedActualPhase.componentSeeds i.1.2 (hgood i.1 i.2) =
      SaturatedActualPhase.componentSeeds j.1.2 (hgood j.1 j.2)
    exact componentSeeds_eq_of_component_eq i.1.2 j.1.2 hc
      (hgood i.1 i.2) (hgood j.1 j.2)

private lemma componentMoment_eq_markedPairs (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    componentMoment t s hgood x y =
      ∑ i ∈ s, ∑ j ∈ s,
        if complementComponent (normalizedHeight ω) i.1 =
            complementComponent (normalizedHeight ω) j.1 then
          markedTerm t i x ω * markedTerm t j y ω else 0 := by
  classical
  rw [← expect_conditionalNormalizedBand_mul,
    expect_conditionalNormalizedBand_mul_markedPairs]
  simp_rw [componentIndex_eq_iff_complementComponent_eq]
  let F : OddFaceIndex → OddFaceIndex → ℝ := fun i j =>
    if complementComponent (normalizedHeight ω) i.1 =
        complementComponent (normalizedHeight ω) j.1 then
      markedTerm t i x ω * markedTerm t j y ω else 0
  change (∑ i : s, ∑ j : s, F i.1 j.1) = ∑ i ∈ s, ∑ j ∈ s, F i j
  calc
    (∑ i : s, ∑ j : s, F i.1 j.1) = ∑ i ∈ s, ∑ j : s, F i j.1 :=
      Finset.sum_coe_sort s (fun i => ∑ j : s, F i j.1)
    _ = ∑ i ∈ s, ∑ j ∈ s, F i j := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact Finset.sum_coe_sort s (F i)

/-- A measurable masked pair-matrix presentation of the physical moment. -/
private noncomputable def measurablePairMoment (t : ℝ) (s : Finset OddFaceIndex)
    (x y : Lattice) (ω : Environment) : ℝ :=
  if GoodSeeds s ω then
    ∑ i ∈ s, ∑ j ∈ s,
      if complementComponent (normalizedHeight ω) i.1 =
          complementComponent (normalizedHeight ω) j.1 then
        markedTerm t i x ω * markedTerm t j y ω else 0
  else 0

private lemma measurableSet_goodSeeds (s : Finset OddFaceIndex) :
    MeasurableSet {ω : Environment | GoodSeeds s ω} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GoodSeeds]
  | @insert i s hi ih =>
    rw [show {ω : Environment | GoodSeeds (insert i s) ω} =
        {ω | FiniteComponentAt i.1 ω} ∩ {ω | GoodSeeds s ω} by
      ext ω
      simp [GoodSeeds]]
    exact (measurableSet_finiteComponentAt i.1).inter ih

private lemma measurable_markedTerm_dyadic (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) (x : Lattice) :
    Measurable (fun ω => markedTerm (dyadicScale n) i x ω) := by
  exact Measurable.ite
    ((AEActualBandData.dyadicBand D hfinite n).measurableSet_isActiveAt i x)
    (measurable_unsignedNormalizedSummand i x) measurable_const

private lemma measurable_measurablePairMoment_dyadic (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (s : Finset OddFaceIndex) (x y : Lattice) :
    Measurable (measurablePairMoment (dyadicScale n) s x y) := by
  classical
  unfold measurablePairMoment
  apply Measurable.ite (measurableSet_goodSeeds s)
  · apply Finset.measurable_sum
    intro i _hi
    apply Finset.measurable_sum
    intro j _hj
    exact Measurable.ite (TorusLimit.measurableSet_complementComponent_eq i.1 j.1)
      ((measurable_markedTerm_dyadic D hfinite n i x).mul
        (measurable_markedTerm_dyadic D hfinite n j y)) measurable_const
  · exact measurable_const

open CompatibleO1

/-- Conditional same-scale physical-component moment on a finite cylinder
containing both native candidate boxes.  It is zero only off the bad cylinder;
on the good event all real component multiplicities are retained. -/
noncomputable def physicalSameScaleMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (ω : Environment) : ℝ :=
  let s := commonDyadicCylinder D hfinite n n x y
  if h : GoodSeeds s ω then
    componentMoment (dyadicScale n) s h x y
  else 0

lemma physicalSameScaleMoment_of_good (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x y) ω) :
    physicalSameScaleMoment D hfinite n x y ω =
      componentMoment (dyadicScale n)
        (commonDyadicCylinder D hfinite n n x y) hgood x y := by
  unfold physicalSameScaleMoment
  dsimp only
  rw [dif_pos hgood]

private lemma physicalSameScaleMoment_eq_measurablePairMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (ω : Environment) :
    physicalSameScaleMoment D hfinite n x y ω =
      measurablePairMoment (dyadicScale n)
        (commonDyadicCylinder D hfinite n n x y) x y ω := by
  classical
  unfold physicalSameScaleMoment measurablePairMoment
  dsimp only
  by_cases h : GoodSeeds (commonDyadicCylinder D hfinite n n x y) ω
  · rw [dif_pos h, if_pos h]
    exact componentMoment_eq_markedPairs (dyadicScale n) _ h x y
  · rw [dif_neg h, if_neg h]

private lemma measurable_physicalSameScaleMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) :
    Measurable (physicalSameScaleMoment D hfinite n x y) := by
  rw [show physicalSameScaleMoment D hfinite n x y =
      measurablePairMoment (dyadicScale n)
        (commonDyadicCylinder D hfinite n n x y) x y by
    funext ω
    exact physicalSameScaleMoment_eq_measurablePairMoment D hfinite n x y ω]
  exact measurable_measurablePairMoment_dyadic D hfinite n _ x y

/-- The nonzero physical-moment random variable is itself integrable.  This
prevents the original same-scale moment identity from relying on Lean's
fallback value for an integral whose integrability is unknown. -/
theorem integrable_physicalSameScaleMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) :
    Integrable (physicalSameScaleMoment D hfinite n x y) D.π := by
  classical
  let s := commonDyadicCylinder D hfinite n n x y
  let C := (s.card : ℝ) * (2 * |dyadicScale n|)
  let K := C * C
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hK : 0 ≤ K := mul_nonneg hC hC
  have hbound {ω : Environment} (hgood : GoodSeeds s ω)
      (ε : physicalComponents s hgood → Bool) :
      |conditionalNormalizedBand (dyadicScale n) s hgood x ε *
        conditionalNormalizedBand (dyadicScale n) s hgood y ε| ≤ K := by
    dsimp only [K]
    rw [abs_mul]
    exact mul_le_mul
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s hgood x ε)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s hgood y ε)
      (abs_nonneg _) hC
  apply Integrable.of_bound
    (measurable_physicalSameScaleMoment D hfinite n x y).aestronglyMeasurable K
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  by_cases hgood : GoodSeeds s ω
  · rw [physicalSameScaleMoment_of_good D hfinite n x y hgood,
      ← expect_conditionalNormalizedBand_mul]
    calc
      |(𝔼 ε : physicalComponents s hgood → Bool,
          conditionalNormalizedBand (dyadicScale n) s hgood x ε *
            conditionalNormalizedBand (dyadicScale n) s hgood y ε)| ≤
          𝔼 ε : physicalComponents s hgood → Bool,
            |conditionalNormalizedBand (dyadicScale n) s hgood x ε *
              conditionalNormalizedBand (dyadicScale n) s hgood y ε| :=
        Finset.abs_expect_le _ _
      _ ≤ 𝔼 _ε : physicalComponents s hgood → Bool, K :=
        Finset.expect_le_expect (fun ε _hε => hbound hgood ε)
      _ = K := Fintype.expect_const _
  · have hz : physicalSameScaleMoment D hfinite n x y ω = 0 := by
      unfold physicalSameScaleMoment
      dsimp only [s] at hgood ⊢
      rw [dif_neg hgood]
    rw [hz, abs_zero]
    exact hK

/-- **Original signed same-scale moment from physical-component E3.**  The
identity is conditional on every selected-field measurable event.  It is not
proved from independent signs at the odd-face marks: the right side is the
quadratic form obtained by summing coherent marks within each component. -/
theorem integral_originalSameScaleMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    (∫ ω in A,
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω *
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω
        ∂D.π) =
      ∫ ω in A, physicalSameScaleMoment D hfinite n x y ω ∂D.π := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale n|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale n) s h x ε *
      conditionalNormalizedBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h x ε)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
        (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        AEActualBandData.normalizedValue B x ω *
          AEActualBandData.normalizedValue B y ω := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite n n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite n n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => AEActualBandData.normalizedValue B x ω *
        AEActualBandData.normalizedValue B y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => AEActualBandData.normalizedValue B x ω *
      AEActualBandData.normalizedValue B y ω) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).mul
        (AEActualBandData.measurable_normalizedValue B y)).aestronglyMeasurable
      (B.sameScaleValueBound * B.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |AEActualBandData.normalizedValue B x ω *
      AEActualBandData.normalizedValue B y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B y ω)
      (abs_nonneg _) B.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound A hA hint.restrict
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = physicalSameScaleMoment D hfinite n x y ω := by
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      dsimp only [F]
      rw [expect_conditionalNormalizedBand_mul]
      exact (physicalSameScaleMoment_of_good D hfinite n x y h).symm
    · rw [dif_neg h]
      unfold physicalSameScaleMoment
      dsimp only [s] at h ⊢
      rw [dif_neg h]
  calc
    (∫ ω in A, AEActualBandData.normalizedValue B x ω *
        AEActualBandData.normalizedValue B y ω ∂D.π) =
        ∫ ω in A, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae (ae_restrict_of_ae hleft_ae.symm)
    _ = ∫ ω in A, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := hfair
    _ = ∫ ω in A, physicalSameScaleMoment D hfinite n x y ω ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ hright


end
end SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
