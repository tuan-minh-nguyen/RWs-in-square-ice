import SquareIce.Components.ComponentConditionalOrthogonality
import SquareIce.Components.ActualComponentLocality

/-!
# Conditional signs of physical components

We use the selected even spins to determine the complementary components and
transport their signs. The fair-sign input is tested on bounded observables
whose coefficients depend on the selected spins, as in Corollary 3.8.
-/

open scoped BigOperators ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume SquareIce.ComponentTranslation
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1

noncomputable section

/-- Even faces carrying the selected spins. -/
abbrev SelectedFaceIndex := {x : Lattice // EvenFace x}

/-- The actual pinned selected-spin field. -/
def selectedField (ω : Environment) : SelectedFaceIndex → ℤ :=
  fun u => evenSpin (normalizedHeight ω) u.1

/-- The sigma-field of the actual selected-spin observation. -/
@[instance_reducible] def selectedGeometrySigma : MeasurableSpace Environment :=
  MeasurableSpace.comap selectedField inferInstance

lemma measurable_selectedField : Measurable selectedField := by
  apply measurable_pi_lambda
  intro u
  exact measurable_evenSpin_normalizedHeight u.1

lemma selectedGeometrySigma_le : selectedGeometrySigma ≤
    (inferInstance : MeasurableSpace Environment) :=
  measurable_selectedField.comap_le

/-- **Cited E3 on the actual physical components.**  On every finite marked
cylinder and its simultaneous finite-component event, bounded observables of
the actual odd spins have the fair independent-product expectation on the
varying partition into physical components.  Testing against every selected
set makes this a conditional law.  The integrability premise rules out a
vacuous equality of Lean's default-valued integrals; it is proved below for
the bounded band products. -/
structure E3PhysicalComponentSignInput (D : StationaryModel) : Prop where
  fair_sign_observable :
    ∀ (s : Finset OddFaceIndex)
      (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
        (physicalComponents s h → Bool) → ℝ) (K : ℝ),
      (∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K) →
      ∀ (A : Set Environment), MeasurableSet[selectedGeometrySigma] A →
      Integrable
          (fun ω => if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0)
          (D.π.restrict A) →
      (∫ ω in A, if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0
          ∂D.π) =
        ∫ ω in A, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
          F h ε) else 0 ∂D.π

namespace E3PhysicalComponentSignInput

variable {D : StationaryModel}

/-- The loose deterministic same-scale bound for a finite conditional physical
band.  It is used only to establish that the E3 observable is bounded and
integrable, not as a moment estimate. -/
lemma abs_conditionalNormalizedBand_le (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    |conditionalNormalizedBand t s hgood x ε| ≤ (s.card : ℝ) * (2 * |t|) := by
  classical
  have hterm (i : s) :
      |(if RadiusActiveAt t i.1 x ω then
          unsignedNormalizedSummand i.1 x ω *
            ComponentSigns.spin (ε (componentIndex hgood i)) else 0)| ≤
        2 * |t| := by
    by_cases hi : RadiusActiveAt t i.1 x ω
    · simp only [hi, if_true]
      obtain ⟨hC, hp, _hl, hu⟩ := hi
      rw [abs_mul]
      have hs : |ComponentSigns.spin (ε (componentIndex hgood i))| = 1 := by
        cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
      rw [hs, mul_one]
      have hsat : |unsignedNormalizedSummand i.1 x ω| ≤
          |AEActualBandData.saturatedSummand i.1 x ω| := by
        unfold unsignedNormalizedSummand AEActualBandData.saturatedSummand
        simp only [abs_mul]
        have hmpos := componentMultiplicity_pos hC
        have hmone : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω) i.1 : ℝ) := by
          exact_mod_cast hmpos
        have hinv : |(componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹| ≤ 1 := by
          rw [abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤
            (componentMultiplicity (normalizedHeight ω) i.1 : ℝ))]
          exact (inv_le_one₀ (by positivity)).mpr hmone
        calc
          |(componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹| *
              |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| ≤
              1 * |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| :=
            mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
          _ ≤ |(oddSpin (normalizedHeight ω) i.1 : ℝ)| *
              |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            rcases oddSpin_eq_or (normalizedHeight ω) i.1 with h | h <;> simp [h]
      apply hsat.trans
      unfold AEActualBandData.saturatedSummand
      rw [abs_mul, componentPotentialOrZero_of_finite hC]
      have hs : |(oddSpin (normalizedHeight ω) i.1 : ℝ)| = 1 := by
        rcases oddSpin_eq_or (normalizedHeight ω) i.1 with h | h <;> simp [h]
      rw [hs, one_mul]
      exact (abs_componentPotential_le_dualRadius
        (normalizedHeight ω) i.1 hC x).trans
        (hu.trans (by linarith [le_abs_self t]))
    · simp [hi, abs_nonneg]
  calc
    |∑ i : s, if RadiusActiveAt t i.1 x ω then
        unsignedNormalizedSummand i.1 x ω *
          ComponentSigns.spin (ε (componentIndex hgood i)) else 0| ≤
        ∑ i : s, 2 * |t| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _hi => hterm i))
    _ = (s.card : ℝ) * (2 * |t|) := by simp [nsmul_eq_mul]

/-- **Original-law cross-band moment.**  The physical E3 input, not an
independent marked-sign field, makes the native normalized bands at distinct
dyadic radii conditionally orthogonal.  Integrating on the common good event
then gives the original cross moment at arbitrary faces. -/
theorem integral_originalCrossMoment_of_ne
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω
        ∂D.π) = 0 := by
  classical
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale m|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale m) s h x ε *
      conditionalNormalizedBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (abs_conditionalNormalizedBand_le (dyadicScale m) s h x ε)
      (abs_conditionalNormalizedBand_le (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        AEActualBandData.normalizedValue Bm x ω *
          AEActualBandData.normalizedValue Bn y ω := by
    rw [dif_pos hgood]
    dsimp only [F, Bm, Bn, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite m n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite m n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue Bm x).mul
        (AEActualBandData.measurable_normalizedValue Bn y)).aestronglyMeasurable
      (Bm.sameScaleValueBound * Bn.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω)
      (abs_nonneg _) Bm.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  have hzero : ∀ ω : Environment,
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      exact expect_conditionalNormalizedBand_mul_of_ne hmn s h x y
    · rw [dif_neg h]
  simp_rw [hzero] at hfair
  simp only [integral_zero] at hfair
  rw [← hfair]
  exact integral_congr_ae hleft_ae.symm

/-- Stationarity transports the original cross moment to every checkerboard
phase and every pair of translated supports.  This remains a covariance
statement, not a spectral-measure construction. -/
theorem integral_originalPhaseCrossMoment_of_ne
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x y : Lattice) :
    (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
        ∂D.π) = 0 := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m)
        (x - z) ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (y - z) ω
  have hzero : (∫ ω, f ω ∂D.π) = 0 := by
    exact integral_originalCrossMoment_of_ne S hfinite hmn (x - z) (y - z)
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π := by
    exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hzero] at htrans
  simpa only [normalizedPhaseValue, f, z] using htrans

end E3PhysicalComponentSignInput

namespace E3Integrity

/-- The complete selected field determines every open dual step. -/
lemma oddOpenStep_eq_of_selectedField_eq {ω η : Environment}
    (h : selectedField ω = selectedField η) (v w : Lattice) :
    OddOpenStep (normalizedHeight ω) v w ↔ OddOpenStep (normalizedHeight η) v w := by
  have hspin (u : Lattice) (hu : EvenFace u) :
      evenSpin (normalizedHeight ω) u = evenSpin (normalizedHeight η) u := by
    simpa only [selectedField] using congrFun h ⟨u, hu⟩
  constructor <;> rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hne⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      rwa [← hspin u hu, ← hspin z hz]⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      rwa [hspin u hu, hspin z hz]⟩

/-- No odd spins or arrow coordinates beyond the selected field enter the
complementary-component geometry. -/
lemma complementComponent_eq_of_selectedField_eq {ω η : Environment}
    (h : selectedField ω = selectedField η) (seed : Lattice) :
    complementComponent (normalizedHeight ω) seed =
      complementComponent (normalizedHeight η) seed := by
  apply complementComponent_eq_of_step_iff
  intro v w _
  exact (oddOpenStep_eq_of_selectedField_eq h v w).symm

/-- A selected-field equality preserves component finiteness at every seed. -/
lemma finiteComponentAt_iff_of_selectedField_eq {ω η : Environment}
    (h : selectedField ω = selectedField η) (seed : Lattice) :
    FiniteComponentAt seed ω ↔ FiniteComponentAt seed η := by
  change (complementComponent (normalizedHeight ω) seed).Finite ↔
    (complementComponent (normalizedHeight η) seed).Finite
  rw [complementComponent_eq_of_selectedField_eq h seed]

/-- In particular every varying marked good event is fixed by the selected
field, including duplicate marks. -/
lemma goodSeeds_iff_of_selectedField_eq {ω η : Environment}
    (h : selectedField ω = selectedField η) (s : Finset OddFaceIndex) :
    GoodSeeds s ω ↔ GoodSeeds s η := by
  constructor <;> intro hg i hi
  · exact (finiteComponentAt_iff_of_selectedField_eq h i.1).mp (hg i hi)
  · exact (finiteComponentAt_iff_of_selectedField_eq h i.1).mpr (hg i hi)

end E3Integrity

namespace CoherentE3

open E3Integrity

/-- Selected even spins at a particular face depend only on `selectedField`. -/
lemma evenSpin_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {u : Lattice} (hu : EvenFace u) :
    evenSpin (normalizedHeight ω) u = evenSpin (normalizedHeight η) u := by
  exact congrFun hgeom ⟨u, hu⟩

/-- The component boundary form is selected-field measurable in the strong
pointwise sense: equal selected fields give literally equal forms. -/
lemma componentForm_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice) :
    componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed) =
      componentForm 1 (evenSpin (normalizedHeight η))
        (complementComponent (normalizedHeight η) seed) := by
  have hcomp := complementComponent_eq_of_selectedField_eq hgeom seed
  funext u v
  by_cases hu : EvenFace u
  · by_cases hv : v ∈ complementComponent (normalizedHeight ω) seed
    · have hv' : v ∈ complementComponent (normalizedHeight η) seed := by
        rw [← hcomp]; exact hv
      simp [componentForm, hu, hv, hv', evenSpin_eq_of_selectedField_eq hgeom hu]
    · have hv' : v ∉ complementComponent (normalizedHeight η) seed := by
        rw [← hcomp]; exact hv
      simp [componentForm, hu, hv, hv']
  · by_cases hv : EvenFace v
    · by_cases huC : u ∈ complementComponent (normalizedHeight ω) seed
      · have huC' : u ∈ complementComponent (normalizedHeight η) seed := by
          rw [← hcomp]; exact huC
        simp [componentForm, hu, hv, huC, huC',
          evenSpin_eq_of_selectedField_eq hgeom hv]
      · have huC' : u ∉ complementComponent (normalizedHeight η) seed := by
          rw [← hcomp]; exact huC
        simp [componentForm, hu, hv, huC, huC']
    · simp [componentForm, hu, hv]

/-- The canonical finite-component primitive is fixed by the selected field. -/
lemma componentPotential_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) (z : Lattice) :
    componentPotential (normalizedHeight ω) seed hω z =
      componentPotential (normalizedHeight η) seed hη z := by
  have hform := componentForm_eq_of_selectedField_eq hgeom seed
  have hgrad : HasGradient (componentPotential (normalizedHeight η) seed hη)
      (componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed)) := by
    rw [hform]
    exact componentPotential_gradient _ _ _
  exact congrFun (finiteSupported_primitive_unique
    (componentPotential_gradient (normalizedHeight ω) seed hω) hgrad
    (componentPotential_finite (normalizedHeight ω) seed hω)
    (componentPotential_finite (normalizedHeight η) seed hη)) z

/-- The deleted-edge dual fill is fixed by the selected field. -/
lemma dualFill_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) :
    dualFill (normalizedHeight ω) seed hω = dualFill (normalizedHeight η) seed hη := by
  have hcomp : complementComponent (normalizedHeight η) seed =
      complementComponent (normalizedHeight ω) seed :=
    (complementComponent_eq_of_selectedField_eq hgeom seed).symm
  have ha := exterior_anchor_eq_of_component_eq hω hη hcomp
  have hform := componentForm_eq_of_selectedField_eq hgeom seed
  have hedge {u v : Lattice} (_huv : Adjacent u v) :
      componentForm 1 (evenSpin (normalizedHeight ω))
          (complementComponent (normalizedHeight ω) seed) u v =
        componentForm 1 (evenSpin (normalizedHeight η))
          (complementComponent (normalizedHeight η) seed) u v :=
    congrFun (congrFun hform u) v
  ext z
  change (¬ ZeroConnected _ z _) ↔ (¬ ZeroConnected _ z _)
  rw [← ha]
  exact not_congr (zeroConnected_iff_of_adjacent hedge z _)

/-- The native dual radius is fixed by the selected field. -/
lemma dualRadius_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) (seed : Lattice)
    (hω : (complementComponent (normalizedHeight ω) seed).Finite)
    (hη : (complementComponent (normalizedHeight η) seed).Finite) :
    dualRadius (normalizedHeight ω) seed hω = dualRadius (normalizedHeight η) seed hη := by
  unfold dualRadius planeFill
  rw [dualFill_eq_of_selectedField_eq hgeom seed hω hη]

/-- Marked physical components depend only on the selected field. -/
lemma physicalComponent_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i : s) :
    physicalComponent hω i = physicalComponent hη i := by
  ext j
  constructor
  · intro hj
    have hj' := (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hω i.1 i.2) j).mp hj
    apply (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hη i.1 i.2) j).mpr
    rwa [← complementComponent_eq_of_selectedField_eq hgeom i.1.1]
  · intro hj
    have hj' := (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hη i.1 i.2) j).mp hj
    apply (SaturatedActualPhase.mem_componentSeeds i.1.2
      (hω i.1 i.2) j).mpr
    rwa [complementComponent_eq_of_selectedField_eq hgeom i.1.1]

/-- The whole varying physical-component family is selected-field covariant. -/
lemma physicalComponents_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) :
    physicalComponents s hω = physicalComponents s hη := by
  ext C
  unfold physicalComponents
  constructor
  · intro hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image.mpr
      ⟨i, hi, (physicalComponent_eq_of_selectedField_eq hgeom hω hη i).symm⟩
  · intro hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image.mpr
      ⟨i, hi, physicalComponent_eq_of_selectedField_eq hgeom hω hη i⟩

/-- Transport signs along equal selected geometry, preserving each underlying
physical component rather than permuting component labels. -/
def transportSigns {ω η : Environment} {s : Finset OddFaceIndex}
    {hω : GoodSeeds s ω} {hη : GoodSeeds s η}
    (hcomp : physicalComponents s hω = physicalComponents s hη)
    (ε : physicalComponents s hω → Bool) : physicalComponents s hη → Bool :=
  fun c => ε ⟨c.1, Eq.mpr
    (congrArg (fun f : Finset (Finset OddFaceIndex) => c.1 ∈ f) hcomp) c.2⟩

@[simp] lemma transportSigns_componentIndex {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (ε : physicalComponents s hω → Bool) (i : s) :
    transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε
        (componentIndex hη i) = ε (componentIndex hω i) := by
  unfold transportSigns componentIndex
  congr 1
  apply Subtype.ext
  exact (physicalComponent_eq_of_selectedField_eq hgeom hω hη i).symm

/-- A coefficient is coherent precisely when it is blind to all non-selected
information after the native varying sign space is canonically transported. -/
def SelectedFieldCoherent {s : Finset OddFaceIndex}
    (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ) : Prop :=
  ∀ {ω η : Environment} (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hgeom : selectedField ω = selectedField η) (ε : physicalComponents s hω → Bool),
    F hω ε = F hη (transportSigns
      (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε)

/-- A bounded observable in the repaired coefficient class. This structure
contains no assertion about the sign law of any measure. -/
structure SelectedSignObservable (s : Finset OddFaceIndex) (K : ℝ) where
  apply : ∀ {ω : Environment} (h : GoodSeeds s ω),
    (physicalComponents s h → Bool) → ℝ
  bounded : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |apply h ε| ≤ K
  coherent : SelectedFieldCoherent apply

/-- Multiplication preserves selected-field coherence. -/
lemma SelectedFieldCoherent.mul {s : Finset OddFaceIndex}
    {F G : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ}
    (hF : SelectedFieldCoherent F) (hG : SelectedFieldCoherent G) :
    SelectedFieldCoherent (fun h ε => F h ε * G h ε) := by
  intro ω η hω hη hgeom ε
  change F hω ε * G hω ε =
    F hη (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) *
      G hη (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε)
  exact congrArg₂ (· * ·) (hF hω hη hgeom ε) (hG hω hη hgeom ε)

/-- The sign-free normalized summand is selected-field covariant on a good
marked cylinder. -/
lemma unsignedNormalizedSummand_eq_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i : s) (x : Lattice) :
    unsignedNormalizedSummand i.1 x ω = unsignedNormalizedSummand i.1 x η := by
  have hcomp := complementComponent_eq_of_selectedField_eq hgeom i.1.1
  unfold unsignedNormalizedSummand componentMultiplicity
  rw [hcomp]
  rw [componentPotentialOrZero_of_finite (hω i.1 i.2),
    componentPotentialOrZero_of_finite (hη i.1 i.2),
    componentPotential_eq_of_selectedField_eq hgeom i.1.1 (hω i.1 i.2) (hη i.1 i.2)]

/-- Radius activity is fixed by selected geometry. -/
lemma radiusActiveAt_iff_of_selectedField_eq {ω η : Environment}
    (hgeom : selectedField ω = selectedField η) {s : Finset OddFaceIndex}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (t : ℝ) (i : s) (x : Lattice) :
    RadiusActiveAt t i.1 x ω ↔ RadiusActiveAt t i.1 x η := by
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    have hCeq : hC = hω i.1 i.2 := Subsingleton.elim _ _
    subst hCeq
    refine ⟨hη i.1 i.2, ?_, ?_, ?_⟩
    · rw [← componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [← dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu
  · rintro ⟨hC, hp, hl, hu⟩
    have hCeq : hC = hη i.1 i.2 := Subsingleton.elim _ _
    subst hCeq
    refine ⟨hω i.1 i.2, ?_, ?_, ?_⟩
    · rw [componentPotential_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hp
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hl
    · rw [dualRadius_eq_of_selectedField_eq hgeom i.1.1
        (hω i.1 i.2) (hη i.1 i.2)]
      exact hu

/-- The conditional normalized band, including its varying physical-component
index type, is an admissible selected-field coefficient. -/
theorem selectedFieldCoherent_conditionalNormalizedBand (t : ℝ)
    (s : Finset OddFaceIndex) (x : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) =>
      conditionalNormalizedBand t s h x) := by
  intro ω η hω hη hgeom ε
  unfold conditionalNormalizedBand
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hactive : RadiusActiveAt t i.1 x ω
  · have hactive' : RadiusActiveAt t i.1 x η :=
      (radiusActiveAt_iff_of_selectedField_eq hgeom hω hη t i x).mp hactive
    simp only [hactive, hactive', if_true]
    rw [unsignedNormalizedSummand_eq_of_selectedField_eq hgeom hω hη i x,
      transportSigns_componentIndex hgeom hω hη ε i]
  · have hnot : ¬ RadiusActiveAt t i.1 x η :=
      (radiusActiveAt_iff_of_selectedField_eq hgeom hω hη t i x).not.mp hactive
    simp [hactive, hnot]

/-- The actual cross-band coefficient used by the old consumer is coherent;
only the quantifier over arbitrary coefficients needed repair. -/
theorem selectedFieldCoherent_bandProduct (tm tn : ℝ)
    (s : Finset OddFaceIndex) (x y : Lattice) :
    SelectedFieldCoherent (fun {ω} (h : GoodSeeds s ω) ε =>
      conditionalNormalizedBand tm s h x ε * conditionalNormalizedBand tn s h y ε) :=
  SelectedFieldCoherent.mul
    (selectedFieldCoherent_conditionalNormalizedBand tm s x)
    (selectedFieldCoherent_conditionalNormalizedBand tn s y)

/-- Bundle one native normalized band with its already established bound and
the new coherence proof. -/
noncomputable def conditionalBandObservable (t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) : SelectedSignObservable s ((s.card : ℝ) * (2 * |t|)) where
  apply h := conditionalNormalizedBand t s h x
  bounded h ε := E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le t s h x ε
  coherent := selectedFieldCoherent_conditionalNormalizedBand t s x

end CoherentE3

namespace CoherentConsumer

open CoherentE3

/-- A conditional physical-sign law tested precisely by bounded
selected-field-coherent observables. Unlike the legacy record, an arbitrary
coefficient cannot inspect the actual signs being resampled. The field still
asserts a nontrivial probability law: it is not a theorem about an arbitrary
`StationaryModel`. -/
structure CoherentE3Input (D : StationaryModel) : Prop where
  fair_sign_observable :
    ∀ (s : Finset OddFaceIndex) (K : ℝ) (F : SelectedSignObservable s K)
      (A : Set Environment), MeasurableSet[selectedGeometrySigma] A →
      Integrable
          (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
          (D.π.restrict A) →
      (∫ ω in A, if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0
          ∂D.π) =
        ∫ ω in A, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
          F.apply h ε) else 0 ∂D.π

/-- The erroneous legacy record is strictly stronger on its quantifier: when
it is available, it specializes to every coherent bounded observable. -/
theorem CoherentE3Input.of_legacy {D : StationaryModel}
    (S : E3PhysicalComponentSignInput D) : CoherentE3Input D where
  fair_sign_observable s K F A hA hint :=
    S.fair_sign_observable s F.apply K F.bounded A hA hint

end CoherentConsumer

end
end SquareIce.ComponentBandBridge.CompatibleO1
