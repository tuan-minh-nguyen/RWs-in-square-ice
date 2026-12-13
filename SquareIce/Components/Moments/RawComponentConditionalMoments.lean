/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Moments.ActualNormalizedSourceEnergy

/-!
# Raw versus one-copy normalized physical-component moments

A seed-saturated raw band contains every odd-face mark of a physical
component. On a finite good cylinder its raw conditional component amplitude
is `m` times the one-copy amplitude, where `m` is the literal component
multiplicity. Consequently its conditional product moment is the one-copy
moment plus `∑ (m² - 1) A(x) A(y)`. At coincident faces the excess is
nonnegative, and a non-unit component with nonzero amplitude gives a strict
inequality. No global unit-multiplicity or fixed-ratio assumption is used.

The original signed dyadic-band identities below explicitly retain the
physical-component `E3PhysicalComponentSignInput`; they do not claim E3 for
the square-ice law, a physical response, or a spectral variance identity.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.RawComponentConditionalMoments

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedSourceEnergy
open CompatibleO1
open SquareIce.TorusLimit

noncomputable section

/-- The unnormalized sign-free contribution of one mark. -/
noncomputable def rawMarkedTerm (t : ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : ℝ :=
  if RadiusActiveAt t i x ω then
    (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ) else 0

/-- Raw finite-cylinder band with one independent fair sign per physical
component. Marks of one component coherently share a sign. -/
noncomputable def conditionalRawBand (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ i : s, if RadiusActiveAt t i.1 x ω then
    (componentPotentialOrZero (normalizedHeight ω) i.1.1 x : ℝ) *
      ComponentSigns.spin (ε (componentIndex hgood i)) else 0

/-- The corresponding literal raw marked cylinder. -/
noncomputable def rawRadiusCylinder (t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if RadiusActiveAt t i x ω then
    AEActualBandData.saturatedSummand i x ω else 0

/-- All raw contributions carrying one physical-component sign. -/
noncomputable def rawComponentAmplitude (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) : ℝ :=
  ∑ i : s, if componentIndex hgood i = c then rawMarkedTerm t i.1 x ω else 0

/-- Exact raw physical-component quadratic form. -/
noncomputable def rawComponentMoment (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) : ℝ :=
  ∑ c : physicalComponents s hgood,
    rawComponentAmplitude t s hgood c x * rawComponentAmplitude t s hgood c y

/-- The exact raw-minus-normalized summand excess. -/
noncomputable def rawMomentExcess (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) : ℝ :=
  ∑ c : physicalComponents s hgood,
    ((componentMultiplicity (normalizedHeight ω)
      (componentRepresentative hgood c).1.1 : ℝ) ^ 2 - 1) *
      componentAmplitude t s hgood c x * componentAmplitude t s hgood c y

lemma conditionalRawBand_eq_rawMarkedTerm (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalRawBand t s hgood x ε =
      ∑ i : s, rawMarkedTerm t i.1 x ω *
        ComponentSigns.spin (ε (componentIndex hgood i)) := by
  classical
  unfold conditionalRawBand rawMarkedTerm
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hi : RadiusActiveAt t i.1 x ω <;> simp [hi]

/-- Raw marks group into coherent physical-component amplitudes. -/
theorem conditionalRawBand_eq_rawComponentAmplitude (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalRawBand t s hgood x ε =
      ∑ c : physicalComponents s hgood,
        rawComponentAmplitude t s hgood c x * ComponentSigns.spin (ε c) := by
  classical
  rw [conditionalRawBand_eq_rawMarkedTerm]
  calc
    (∑ i : s, rawMarkedTerm t i.1 x ω *
        ComponentSigns.spin (ε (componentIndex hgood i))) =
        ∑ i : s, ∑ c : physicalComponents s hgood,
          if componentIndex hgood i = c then
            rawMarkedTerm t i.1 x ω * ComponentSigns.spin (ε c) else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
    _ = ∑ c : physicalComponents s hgood, ∑ i : s,
          if componentIndex hgood i = c then
            rawMarkedTerm t i.1 x ω * ComponentSigns.spin (ε c) else 0 :=
      Finset.sum_comm
    _ = ∑ c : physicalComponents s hgood,
        rawComponentAmplitude t s hgood c x * ComponentSigns.spin (ε c) := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [rawComponentAmplitude, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hic : componentIndex hgood i = c <;> simp [hic]

/-- Exact raw conditional product moment. -/
theorem expect_conditionalRawBand_mul (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalRawBand t s hgood x ε * conditionalRawBand t s hgood y ε) =
      rawComponentMoment t s hgood x y := by
  classical
  simp_rw [conditionalRawBand_eq_rawComponentAmplitude]
  simpa only [rawComponentMoment, Finset.univ_inter, Finset.sum_const_zero,
    ComponentSigns.band] using
    (ComponentSigns.expect_band_mul
      (Finset.univ : Finset (physicalComponents s hgood)) Finset.univ
      (fun c => rawComponentAmplitude t s hgood c x)
      (fun c => rawComponentAmplitude t s hgood c y))

/-- Exact raw conditional second moment. -/
theorem expect_conditionalRawBand_sq (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalRawBand t s hgood x ε) ^ 2) =
      ∑ c : physicalComponents s hgood, (rawComponentAmplitude t s hgood c x) ^ 2 := by
  simpa only [pow_two, rawComponentMoment] using
    (expect_conditionalRawBand_mul t s hgood x x)

/-- Actual physical signs recover the literal raw marked cylinder. -/
theorem conditionalRawBand_actualComponentSigns (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    conditionalRawBand t s hgood x (actualComponentSigns hgood) =
      rawRadiusCylinder t s x ω := by
  classical
  unfold conditionalRawBand rawRadiusCylinder
  rw [← Finset.sum_coe_sort s (fun i : OddFaceIndex =>
    if RadiusActiveAt t i x ω then AEActualBandData.saturatedSummand i x ω else 0)]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hactive : RadiusActiveAt t i.1 x ω
  · simp only [if_pos hactive, spin_actualComponentSigns_componentIndex]
    unfold AEActualBandData.saturatedSummand
    ring
  · simp [hactive]

/-- A cylinder containing the native candidate box computes the complete raw
value of that dyadic band. -/
lemma rawRadiusCylinder_eq_value (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hs : (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆ s) :
    rawRadiusCylinder (dyadicScale n) s x ω =
      (AEActualBandData.dyadicBand D hfinite n).value x ω := by
  classical
  rw [AEActualBandData.value_eq_sum_seedBoxCandidates]
  unfold rawRadiusCylinder
  symm
  apply Finset.sum_subset hs
  intro i _hi his
  let B := AEActualBandData.dyadicBand D hfinite n
  have hnB : ¬ B.IsActiveAt i x ω := by
    intro hn
    exact his (B.mem_seedBoxCandidates_of_active hn)
  have hn : ¬ RadiusActiveAt (dyadicScale n) i x ω := hnB
  dsimp only [B] at hnB
  simp [hnB]

/-- On a good cylinder the raw marked term is exactly `m` times the normalized
term; the proof uses finiteness only at that marked component. -/
theorem rawMarkedTerm_eq_multiplicity_mul_markedTerm (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (i : s) (x : Lattice) :
    rawMarkedTerm t i.1 x ω =
      (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) * markedTerm t i.1 x ω := by
  by_cases ha : RadiusActiveAt t i.1 x ω
  · rw [rawMarkedTerm, markedTerm, if_pos ha, if_pos ha]
    unfold unsignedNormalizedSummand
    have hm : (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (componentMultiplicity_pos (hgood i.1 i.2)))
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  · simp [rawMarkedTerm, markedTerm, ha]

/-- A raw physical-component amplitude is its common multiplicity times the
one-copy amplitude. Multiplicity is independent of the representative. -/
theorem rawComponentAmplitude_eq_multiplicity_mul (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (c : physicalComponents s hgood) (x : Lattice) :
    rawComponentAmplitude t s hgood c x =
      (componentMultiplicity (normalizedHeight ω)
        (componentRepresentative hgood c).1.1 : ℝ) *
      componentAmplitude t s hgood c x := by
  classical
  let j := componentRepresentative hgood c
  have hm (i : s) (hic : componentIndex hgood i = c) :
      (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) =
        (componentMultiplicity (normalizedHeight ω) j.1.1 : ℝ) := by
    have hnat : componentMultiplicity (normalizedHeight ω) j.1.1 =
        componentMultiplicity (normalizedHeight ω) i.1.1 := by
      dsimp only [j]
      rw [← hic]
      exact componentMultiplicity_eq_of_mem (representative_mem_component hgood i)
    exact_mod_cast hnat.symm
  unfold rawComponentAmplitude componentAmplitude
  calc
    (∑ i : s, if componentIndex hgood i = c then rawMarkedTerm t i.1 x ω else 0) =
        ∑ i : s, if componentIndex hgood i = c then
          (componentMultiplicity (normalizedHeight ω) i.1.1 : ℝ) *
            markedTerm t i.1 x ω else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [rawMarkedTerm_eq_multiplicity_mul_markedTerm t s hgood i x]
    _ = ∑ i : s, (componentMultiplicity (normalizedHeight ω) j.1.1 : ℝ) *
        (if componentIndex hgood i = c then markedTerm t i.1 x ω else 0) := by
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hic : componentIndex hgood i = c
      · simp only [hic, if_true]
        rw [hm i hic]
      · simp [hic]
    _ = (componentMultiplicity (normalizedHeight ω) j.1.1 : ℝ) *
        ∑ i : s, if componentIndex hgood i = c then markedTerm t i.1 x ω else 0 := by
      rw [Finset.mul_sum]

/-- Exact raw-minus-normalized moment identity at arbitrary faces. -/
theorem rawComponentMoment_sub_componentMoment (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    rawComponentMoment t s hgood x y - componentMoment t s hgood x y =
      rawMomentExcess t s hgood x y := by
  classical
  unfold rawComponentMoment componentMoment rawMomentExcess
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [rawComponentAmplitude_eq_multiplicity_mul,
    rawComponentAmplitude_eq_multiplicity_mul]
  ring

/-- At coincident faces every raw excess summand is nonnegative. -/
theorem rawMomentExcess_self_nonneg (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice) :
    0 ≤ rawMomentExcess t s hgood x x := by
  classical
  unfold rawMomentExcess
  apply Finset.sum_nonneg
  intro c _hc
  have hm : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω)
      (componentRepresentative hgood c).1.1 : ℝ) := by
    exact_mod_cast componentMultiplicity_pos
      (hgood (componentRepresentative hgood c).1 (componentRepresentative hgood c).2)
  have hf : 0 ≤ (componentMultiplicity (normalizedHeight ω)
      (componentRepresentative hgood c).1.1 : ℝ) ^ 2 - 1 := by nlinarith
  convert mul_nonneg hf (sq_nonneg (componentAmplitude t s hgood c x)) using 1
  ring

/-- The raw second moment dominates the one-copy normalized second moment,
with no numerical upper bound on any multiplicity. -/
theorem componentMoment_le_rawComponentMoment_self (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    componentMoment t s hgood x x ≤ rawComponentMoment t s hgood x x := by
  have hd := rawComponentMoment_sub_componentMoment t s hgood x x
  have he := rawMomentExcess_self_nonneg t s hgood x
  linarith

/-- One non-unit physical component with nonzero amplitude gives a strict raw
second-moment excess. -/
theorem componentMoment_lt_rawComponentMoment_self_of_nonunit (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (c : physicalComponents s hgood)
    (hm : 1 < componentMultiplicity (normalizedHeight ω)
      (componentRepresentative hgood c).1.1)
    (ha : componentAmplitude t s hgood c x ≠ 0) :
    componentMoment t s hgood x x < rawComponentMoment t s hgood x x := by
  classical
  have hpos : 0 < rawMomentExcess t s hgood x x := by
    unfold rawMomentExcess
    apply Finset.sum_pos'
    · intro d _hd
      have hm' : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω)
          (componentRepresentative hgood d).1.1 : ℝ) := by
        exact_mod_cast componentMultiplicity_pos
          (hgood (componentRepresentative hgood d).1 (componentRepresentative hgood d).2)
      have hf : 0 ≤ (componentMultiplicity (normalizedHeight ω)
          (componentRepresentative hgood d).1.1 : ℝ) ^ 2 - 1 := by nlinarith
      convert mul_nonneg hf (sq_nonneg (componentAmplitude t s hgood d x)) using 1
      ring
    · refine ⟨c, Finset.mem_univ c, ?_⟩
      have hm' : (1 : ℝ) < (componentMultiplicity (normalizedHeight ω)
          (componentRepresentative hgood c).1.1 : ℝ) := by exact_mod_cast hm
      have ha' : 0 < (componentAmplitude t s hgood c x) ^ 2 := sq_pos_of_ne_zero ha
      have hf : 0 < (componentMultiplicity (normalizedHeight ω)
          (componentRepresentative hgood c).1.1 : ℝ) ^ 2 - 1 := by nlinarith
      convert mul_pos hf ha' using 1
      ring
  have hd := rawComponentMoment_sub_componentMoment t s hgood x x
  linarith

/-- Raw normalized-moment equality holds under unit multiplicity on precisely
the components with nonzero amplitude. -/
theorem rawComponentMoment_eq_componentMoment_of_unitMultiplicity (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice)
    (hunit : ∀ c : physicalComponents s hgood,
      componentAmplitude t s hgood c x ≠ 0 →
      componentAmplitude t s hgood c y ≠ 0 →
      componentMultiplicity (normalizedHeight ω)
        (componentRepresentative hgood c).1.1 = 1) :
    rawComponentMoment t s hgood x y = componentMoment t s hgood x y := by
  classical
  have he : rawMomentExcess t s hgood x y = 0 := by
    unfold rawMomentExcess
    apply Finset.sum_eq_zero
    intro c _hc
    by_cases hx : componentAmplitude t s hgood c x = 0
    · simp [hx]
    by_cases hy : componentAmplitude t s hgood c y = 0
    · simp [hy]
    rw [hunit c hx hy]
    norm_num
  have hd := rawComponentMoment_sub_componentMoment t s hgood x y
  linarith

/-- Exact raw dictionary against the existing duplicate-free rooted-shell
energy: the normalized moment is replaced by itself plus the explicit
multiplicity excess. -/
theorem rawComponentMoment_self_eq_rootedShellEnergy_add_excess
    {ω : Environment} {s : Finset OddFaceIndex} {r : Finset Lattice}
    {t : ℝ} {x : Lattice}
    (hs : s.image (fun i : OddFaceIndex => i.1) = r)
    (hr : r = rootedSeedCandidates x (2 * t)) (hgood : GoodSeeds s ω) :
    rawComponentMoment t s hgood x x =
      rootedShellEnergy (normalizedHeight ω) r x t (2 * t) +
        rawMomentExcess t s hgood x x := by
  have hn := componentMoment_eq_rootedShellEnergy hs hr hgood
  have hd := rawComponentMoment_sub_componentMoment t s hgood x x
  linarith

/-- Left complete native raw dyadic field on the common cylinder. -/
lemma conditionalRawBand_actual_eq_value_left (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite m n x y) ω) :
    conditionalRawBand (dyadicScale m)
        (commonDyadicCylinder D hfinite m n x y) hgood x (actualComponentSigns hgood) =
      (AEActualBandData.dyadicBand D hfinite m).value x ω := by
  rw [conditionalRawBand_actualComponentSigns]
  exact rawRadiusCylinder_eq_value D hfinite m _ x ω Finset.subset_union_left

/-- Right complete native raw dyadic field on the common cylinder. -/
lemma conditionalRawBand_actual_eq_value_right (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite m n x y) ω) :
    conditionalRawBand (dyadicScale n)
        (commonDyadicCylinder D hfinite m n x y) hgood y (actualComponentSigns hgood) =
      (AEActualBandData.dyadicBand D hfinite n).value y ω := by
  rw [conditionalRawBand_actualComponentSigns]
  exact rawRadiusCylinder_eq_value D hfinite n _ y ω Finset.subset_union_right

/-- Raw physical-component moment on the common native candidate cylinder. -/
noncomputable def rawPhysicalSameScaleMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (ω : Environment) : ℝ :=
  let s := commonDyadicCylinder D hfinite n n x y
  if h : GoodSeeds s ω then rawComponentMoment (dyadicScale n) s h x y else 0

lemma rawPhysicalSameScaleMoment_of_good (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x y) ω) :
    rawPhysicalSameScaleMoment D hfinite n x y ω =
      rawComponentMoment (dyadicScale n)
        (commonDyadicCylinder D hfinite n n x y) hgood x y := by
  unfold rawPhysicalSameScaleMoment
  dsimp only
  rw [dif_pos hgood]

/-- The raw band has the same loose finite-cylinder bound as the normalized
band; no reciprocal multiplicity is needed in the proof. -/
lemma abs_conditionalRawBand_le (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    |conditionalRawBand t s hgood x ε| ≤ (s.card : ℝ) * (2 * |t|) := by
  classical
  have hterm (i : s) :
      |(if RadiusActiveAt t i.1 x ω then
          (componentPotentialOrZero (normalizedHeight ω) i.1.1 x : ℝ) *
            ComponentSigns.spin (ε (componentIndex hgood i)) else 0)| ≤ 2 * |t| := by
    by_cases hi : RadiusActiveAt t i.1 x ω
    · simp only [hi, if_true]
      obtain ⟨hC, _hp, _hl, hu⟩ := hi
      rw [abs_mul, componentPotentialOrZero_of_finite hC]
      have hs : |ComponentSigns.spin (ε (componentIndex hgood i))| = 1 := by
        cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
      rw [hs, mul_one]
      exact (abs_componentPotential_le_dualRadius
        (normalizedHeight ω) i.1.1 hC x).trans
        (hu.trans (by linarith [le_abs_self t]))
    · simp [hi, abs_nonneg]
  calc
    |∑ i : s, if RadiusActiveAt t i.1 x ω then
        (componentPotentialOrZero (normalizedHeight ω) i.1.1 x : ℝ) *
          ComponentSigns.spin (ε (componentIndex hgood i)) else 0| ≤
        ∑ i : s, 2 * |t| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _hi => hterm i))
    _ = (s.card : ℝ) * (2 * |t|) := by simp [nsmul_eq_mul]

/-- **Original signed raw same-scale moment from physical-component E3.**
The right side retains every component multiplicity. -/
theorem integral_originalRawSameScaleMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x y : Lattice) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    (∫ ω in A,
        (AEActualBandData.dyadicBand D hfinite n).value x ω *
        (AEActualBandData.dyadicBand D hfinite n).value y ω ∂D.π) =
      ∫ ω in A, rawPhysicalSameScaleMoment D hfinite n x y ω ∂D.π := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale n|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalRawBand (dyadicScale n) s h x ε *
      conditionalRawBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (abs_conditionalRawBand_le (dyadicScale n) s h x ε)
      (abs_conditionalRawBand_le (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        B.value x ω * B.value y ω := by
    rw [dif_pos hgood]
    dsimp only [F, B, s]
    rw [conditionalRawBand_actual_eq_value_left D hfinite n n x y hgood,
      conditionalRawBand_actual_eq_value_right D hfinite n n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => B.value x ω * B.value y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => B.value x ω * B.value y ω) D.π := by
    apply Integrable.of_bound
      ((B.measurable_value x).mul (B.measurable_value y)).aestronglyMeasurable
      (B.sameScaleValueBound * B.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |B.value x ω * B.value y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul (B.abs_value_le_sameScaleValueBound x ω)
      (B.abs_value_le_sameScaleValueBound y ω) (abs_nonneg _)
      B.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound A hA hint.restrict
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = rawPhysicalSameScaleMoment D hfinite n x y ω := by
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      dsimp only [F]
      rw [expect_conditionalRawBand_mul]
      exact (rawPhysicalSameScaleMoment_of_good D hfinite n x y h).symm
    · rw [dif_neg h]
      unfold rawPhysicalSameScaleMoment
      dsimp only [s] at h ⊢
      rw [dif_neg h]
  calc
    (∫ ω in A, B.value x ω * B.value y ω ∂D.π) =
        ∫ ω in A, (if h : GoodSeeds s ω then
          F h (actualComponentSigns h) else 0) ∂D.π :=
      integral_congr_ae (ae_restrict_of_ae hleft_ae.symm)
    _ = ∫ ω in A, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) ∂D.π := hfair
    _ = ∫ ω in A, rawPhysicalSameScaleMoment D hfinite n x y ω ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ hright

/-- Full-measure raw second-moment dictionary, with E3 explicit. -/
theorem integral_originalRawSecondMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, ((AEActualBandData.dyadicBand D hfinite n).value x ω) ^ 2 ∂D.π) =
      ∫ ω, rawPhysicalSameScaleMoment D hfinite n x x ω ∂D.π := by
  simpa only [Measure.restrict_univ, pow_two] using
    integral_originalRawSameScaleMoment S hfinite n x x Set.univ MeasurableSet.univ

/-- Stationarity transports the raw second-moment dictionary to either
checkerboard phase without erasing the translated support. -/
theorem integral_originalRawPhaseSecondMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) :
    (∫ ω, ((AEActualBandData.dyadicBand D hfinite n).phaseValue σ x ω) ^ 2 ∂D.π) =
      ∫ ω, rawPhysicalSameScaleMoment D hfinite n
        (x - phaseAnchor σ)
        (x - phaseAnchor σ) ω ∂D.π := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    ((AEActualBandData.dyadicBand D hfinite n).value (x - z) ω) ^ 2
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π :=
    MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [integral_originalRawSecondMoment S hfinite n (x - z)] at htrans
  simpa only [AEActualBandData.phaseValue, f, z] using htrans

end
end SquareIce.ComponentBandBridge.RawComponentConditionalMoments
