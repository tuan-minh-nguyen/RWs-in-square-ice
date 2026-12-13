import SquareIce.Components.E3NonvacuousSignLaw
import SquareIce.TorusLimit.FlatStarRemoteIndependence
import SquareIce.Analysis.HeightSpectrum.AugmentedCutoffSpectral

/-!
# Pinned finite sign laws and an E3 input-integrity obstruction

A conditional Rademacher calculation needs two different invariances. The
conditioning event must be fixed by the physical flips, and the coefficient of
a sign observable must also be fixed by those flips. The latter is the precise
selected-field coherence condition. We prove the resulting bounded-observable
identity for a finite Boolean action by averaging over the full group of sign
translations, rather than by postulating independent signs at marks.

We also record why the universal quantifier in the present
`E3PhysicalComponentSignInput` cannot be read as a selected-field statement.
Its observable is allowed to inspect the actual odd signs. On a charged plus
fibre this gives a left integral of positive mass, while its fair average is
identically zero. This uses an integrable actual observable, so it is not the
default-valued integral defect isolated in `E3NonvacuousSignLaw`.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3

noncomputable section

/-! ## Averaging over the finite physical flip group -/

/-- Toggle the coordinates selected by `b` in a Boolean sign vector. -/
def signToggle {ι : Type*} (b s : ι → Bool) : ι → Bool :=
  fun i => if b i then !(s i) else s i

@[simp] lemma signToggle_toggle {ι : Type*} (b s : ι → Bool) :
    signToggle b (signToggle b s) = s := by
  funext i
  by_cases hb : b i <;> simp [signToggle, hb]

/-- Translation by a fixed sign vector is an involution, hence a bijection. -/
def signToggleEquiv {ι : Type*} (s : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun b := signToggle b s
  invFun b := signToggle b s
  left_inv b := by
    funext i
    by_cases hb : b i <;> by_cases hs : s i <;> simp [signToggle, hb, hs]
  right_inv b := by
    funext i
    by_cases hb : b i <;> by_cases hs : s i <;> simp [signToggle, hb, hs]

lemma expect_signToggle {ι : Type*} [DecidableEq ι] [Fintype ι]
    (F : (ι → Bool) → ℝ)
    (s : ι → Bool) :
    (𝔼 b : ι → Bool, F (signToggle b s)) = 𝔼 ε : ι → Bool, F ε := by
  exact Fintype.expect_equiv (signToggleEquiv s) _ _ (fun _ => rfl)

lemma sign_transform_univ {ι Ω : Type*} [DecidableEq ι] [Fintype ι]
    (D : FiniteSignAction.Data ι Ω) (b : ι → Bool) (ω : Ω) :
    D.sign (D.transform b Finset.univ.toList ω) = signToggle b (D.sign ω) := by
  funext i
  exact D.sign_transform_univ b ω i

/-- Coefficient invariance is inherited by every word in the flip group. -/
lemma observable_transform {ι Ω : Type*} [DecidableEq ι]
    (D : FiniteSignAction.Data ι Ω) (F : Ω → (ι → Bool) → ℝ)
    (hF : ∀ i ω ε, F (D.flip i ω) ε = F ω ε)
    (b : ι → Bool) (l : List ι) (ω : Ω) (ε : ι → Bool) :
    F (D.transform b l ω) ε = F ω ε := by
  induction l generalizing ω ε with
  | nil => rfl
  | cons a l ih =>
      change F ((if b a then D.flip a else Equiv.refl Ω)
        (D.transform b l ω)) ε = F ω ε
      cases hb : b a
      · simpa [hb] using ih ω ε
      · simp only [hb, if_true, Equiv.coe_fn_mk]
        rw [hF]
        exact ih ω ε

/-- **Finite equal-sign Rademacher transport.** Uniform finite flipping gives
exactly the product fair-sign average for every real observable whose
coefficient is invariant under the physical flips. -/
theorem expect_signObservable_of_flip_invariant {ι Ω : Type*}
    [DecidableEq ι] [Fintype ι] [Fintype Ω]
    (D : FiniteSignAction.Data ι Ω) (F : Ω → (ι → Bool) → ℝ)
    (hF : ∀ i ω ε, F (D.flip i ω) ε = F ω ε) :
    (𝔼 ω, F ω (D.sign ω)) = 𝔼 ω, (𝔼 ε : ι → Bool, F ω ε) := by
  have hstep (b : ι → Bool) :
      (𝔼 ω, F ω (D.sign ω)) =
        𝔼 ω, F ω (signToggle b (D.sign ω)) := by
    symm
    apply Fintype.expect_equiv (D.transform b Finset.univ.toList)
    intro ω
    rw [sign_transform_univ]
    exact (observable_transform D F hF b Finset.univ.toList ω _).symm
  calc
    (𝔼 ω, F ω (D.sign ω)) =
        𝔼 _b : ι → Bool, (𝔼 ω, F ω (D.sign ω)) := by simp
    _ = 𝔼 b : ι → Bool, (𝔼 ω, F ω (signToggle b (D.sign ω))) := by
      apply Finset.expect_congr rfl
      intro b _hb
      exact hstep b
    _ = 𝔼 ω, (𝔼 b : ι → Bool, F ω (signToggle b (D.sign ω))) := by
      exact Finset.expect_comm Finset.univ Finset.univ _
    _ = 𝔼 ω, (𝔼 ε : ι → Bool, F ω ε) := by
      apply Finset.expect_congr rfl
      intro ω _hω
      exact expect_signToggle (fun ε => F ω ε) (D.sign ω)

/-- Measure form of finite Rademacher transport on the uniform finite law.
Both sides are genuinely integrable because the sample spaces are finite. -/
theorem integral_signObservable_of_flip_invariant {ι Ω : Type*}
    [DecidableEq ι] [Fintype ι] [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D : FiniteSignAction.Data ι Ω) (F : Ω → (ι → Bool) → ℝ)
    (hF : ∀ i ω ε, F (D.flip i ω) ε = F ω ε) :
    Integrable (fun ω => F ω (D.sign ω))
        (PMF.uniformOfFintype Ω).toMeasure ∧
      Integrable (fun ω => (𝔼 ε : ι → Bool, F ω ε))
        (PMF.uniformOfFintype Ω).toMeasure ∧
      (∫ ω, F ω (D.sign ω) ∂(PMF.uniformOfFintype Ω).toMeasure) =
        ∫ ω, (𝔼 ε : ι → Bool, F ω ε) ∂(PMF.uniformOfFintype Ω).toMeasure := by
  have hactual : Integrable (fun ω => F ω (D.sign ω))
      (PMF.uniformOfFintype Ω).toMeasure := Integrable.of_finite
  have hfair : Integrable (fun ω => (𝔼 ε : ι → Bool, F ω ε))
      (PMF.uniformOfFintype Ω).toMeasure := Integrable.of_finite
  refine ⟨hactual, hfair, ?_⟩
  rw [TorusLimit.integral_uniformPmfMeasure,
    TorusLimit.integral_uniformPmfMeasure]
  have h := expect_signObservable_of_flip_invariant D F hF
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card] at h
  exact h

/-! ## Actual modulated observables expose the E3 coherence issue -/

/-- The positive part of one actual physical-component spin on a marked good
cylinder. This observable uses the actual signs as coefficients; it is not
selected-field coherent in general. -/
def actualPlusObservable {s : Finset OddFaceIndex} (i : s) (ω : Environment) : ℝ :=
  if h : GoodSeeds s ω then
    if actualComponentSigns h (componentIndex h i) then 1 else 0
  else 0

/-- The same observable evaluated at an arbitrary conditional sign vector. -/
def modulatedSpinObservable {s : Finset OddFaceIndex} (i : s)
    {ω : Environment} (h : GoodSeeds s ω) :
    (physicalComponents s h → Bool) → ℝ := fun ε =>
  if actualComponentSigns h (componentIndex h i) then
    ComponentSigns.spin (ε (componentIndex h i)) else 0

lemma modulatedSpinObservable_actual {s : Finset OddFaceIndex} (i : s)
    {ω : Environment} (h : GoodSeeds s ω) :
    modulatedSpinObservable i h (actualComponentSigns h) =
      actualPlusObservable i ω := by
  rw [modulatedSpinObservable, actualPlusObservable, dif_pos h]
  by_cases hi : actualComponentSigns h (componentIndex h i)
  · simp [hi, ComponentSigns.spin]
  · simp [hi]

lemma modulatedSpinObservable_bounded {s : Finset OddFaceIndex} (i : s)
    {ω : Environment} (h : GoodSeeds s ω)
    (ε : physicalComponents s h → Bool) :
    |modulatedSpinObservable i h ε| ≤ 1 := by
  rw [modulatedSpinObservable]
  by_cases hi : actualComponentSigns h (componentIndex h i)
  · cases ε (componentIndex h i) <;> simp [hi, ComponentSigns.spin]
  · simp [hi]

/-- Its fair average is identically zero, including away from the good event.
Hence the right integral is an actual integral of zero, not a default value. -/
lemma expect_modulatedSpinObservable {s : Finset OddFaceIndex} (i : s)
    {ω : Environment} (h : GoodSeeds s ω) :
    (𝔼 ε : physicalComponents s h → Bool, modulatedSpinObservable i h ε) = 0 := by
  simp only [modulatedSpinObservable]
  by_cases hi : actualComponentSigns h (componentIndex h i)
  · simp only [hi, if_true, ComponentSigns.expect_spin_eval]
  · simp [hi]

lemma actualPlusObservable_nonneg {s : Finset OddFaceIndex} (i : s)
    (ω : Environment) : 0 ≤ actualPlusObservable i ω := by
  rw [actualPlusObservable]
  split_ifs <;> norm_num

/-- **E3 input-integrity obstruction.** The existing universal E3 premise,
if applied to this actual-sign-modulated observable, forces its integral to
vanish. Coefficient invariance under flips, or equivalent selected-field
measurability, must therefore accompany conditioning of the test set. -/
theorem integral_actualPlusObservable_eq_zero_of_unrestricted_E3
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (s : Finset OddFaceIndex) (i : s)
    (A : Set Environment) (hA : MeasurableSet[selectedGeometrySigma] A)
    (hint : Integrable (actualPlusObservable i) (D.π.restrict A)) :
    (∫ ω in A, actualPlusObservable i ω ∂D.π) = 0 := by
  have hleft : (fun ω => if h : GoodSeeds s ω then
      modulatedSpinObservable i h (actualComponentSigns h) else 0) =
      actualPlusObservable i := by
    funext ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h, modulatedSpinObservable_actual i h]
    · rw [dif_neg h, actualPlusObservable, dif_neg h]
  have hfair : (fun ω => if h : GoodSeeds s ω then
      (𝔼 ε : physicalComponents s h → Bool, modulatedSpinObservable i h ε)
      else 0) = fun _ => (0 : ℝ) := by
    funext ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h, expect_modulatedSpinObservable i h]
    · rw [dif_neg h]
  have hE := S.fair_sign_observable s
    (fun {ω} h => modulatedSpinObservable i h) 1
    (fun h ε => modulatedSpinObservable_bounded i h ε) A hA (by
      rw [hleft]
      exact hint)
  rw [hleft, hfair, integral_zero] at hE
  exact hE

/-- Non-vacuous form: a strictly positive integral of the actual plus
observable refutes the unrestricted E3 premise. -/
theorem not_unrestricted_E3_of_actualPlus_integral_pos
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (s : Finset OddFaceIndex) (i : s)
    (A : Set Environment) (hA : MeasurableSet[selectedGeometrySigma] A)
    (hint : Integrable (actualPlusObservable i) (D.π.restrict A))
    (hpos : 0 < ∫ ω in A, actualPlusObservable i ω ∂D.π) : False := by
  rw [integral_actualPlusObservable_eq_zero_of_unrestricted_E3
    S s i A hA hint] at hpos
  exact lt_irrefl 0 hpos


/-! ## The actual two-flat-star square-ice slice -/

open TorusLimit TorusLimit.FlatStar SquareIce.Environment.Torus

/-- The first periodized component reversal as an equivalence of the actual
finite zero-winding square-ice sector. -/
def flatFirstEquiv (n : ℕ) [NeZero n] (x y : Lattice) :
    TwoFlatStarEnvironment n x y ≃ TwoFlatStarEnvironment n x y :=
  (twoFlatStarSignData n x y).flip true

/-- The second periodized component reversal as an equivalence. -/
def flatSecondEquiv (n : ℕ) [NeZero n] (x y : Lattice) :
    TwoFlatStarEnvironment n x y ≃ TwoFlatStarEnvironment n x y :=
  (twoFlatStarSignData n x y).flip false

/-- The actual first reversal preserves the normalized uniform finite law. -/
theorem measurePreserving_flatFirstEquiv (n : ℕ) [NeZero n] (x y : Lattice)
    [Nonempty (TwoFlatStarEnvironment n x y)]
    [MeasurableSpace (TwoFlatStarEnvironment n x y)]
    [MeasurableSingletonClass (TwoFlatStarEnvironment n x y)] :
    MeasurePreserving (flatFirstEquiv n x y)
      (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure
      (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  exact TorusLimit.uniformPmfMeasure_map_equiv (flatFirstEquiv n x y)

/-- The actual second reversal preserves the same finite law. -/
theorem measurePreserving_flatSecondEquiv (n : ℕ) [NeZero n] (x y : Lattice)
    [Nonempty (TwoFlatStarEnvironment n x y)]
    [MeasurableSpace (TwoFlatStarEnvironment n x y)]
    [MeasurableSingletonClass (TwoFlatStarEnvironment n x y)] :
    MeasurePreserving (flatSecondEquiv n x y)
      (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure
      (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  exact TorusLimit.uniformPmfMeasure_map_equiv (flatSecondEquiv n x y)

/-- On an even period, an even face cannot lie in the residue class of an
odd face. This is the parity input which makes residue negation invisible to
the complete selected field. -/
lemma vertexMod_even_ne_odd {n : ℕ} (hn : Even n) {x u : Lattice}
    (hx : OddFace x) (hu : EvenFace u) : vertexMod n u ≠ vertexMod n x := by
  intro heq
  have hz : vertexMod n (u - x) = 0 := by
    rw [vertexMod_sub, heq]
    exact sub_self _
  have he : EvenFace (u - x) :=
    Analysis.AugmentedCutoffSpectral.evenFace_of_vertexMod_eq_zero_of_even hn hz
  have hex : EvenFace x := by
    rcases he with ⟨a, ha⟩
    rcases hu with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    change (u.1 - x.1) + (u.2 - x.2) = a + a at ha
    change u.1 + u.2 = b + b at hb
    omega
  exact not_evenFace_of_oddFace hx hex

/-- The first actual reversal fixes the complete selected field, not merely a
finite list of selected coordinates. -/
lemma selectedField_periodicLift_flipFirst {n : ℕ} [NeZero n]
    (hn : Even n) {x : Lattice} (hx : OddFace x) {y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    selectedField (periodicLift (flipFirst n ω).1.1) =
      selectedField (periodicLift ω.1.1) := by
  funext u
  change evenSpin (normalizedHeight (periodicLift (flipFirst n ω).1.1)) u.1 =
    evenSpin (normalizedHeight (periodicLift ω.1.1)) u.1
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipFirst]
  change signPow ((negateResidue n x (zeroWindingHeight ω.1) u.1) / 2) =
    signPow (((zeroWindingHeight ω.1).1.1 u.1) / 2)
  rw [negateResidue, if_neg (vertexMod_even_ne_odd hn hx u.2)]

/-- The second actual reversal also fixes the complete selected field. -/
lemma selectedField_periodicLift_flipSecond {n : ℕ} [NeZero n]
    (hn : Even n) {x y : Lattice} (hy : OddFace y)
    (ω : TwoFlatStarEnvironment n x y) :
    selectedField (periodicLift (flipSecond n ω).1.1) =
      selectedField (periodicLift ω.1.1) := by
  funext u
  change evenSpin (normalizedHeight (periodicLift (flipSecond n ω).1.1)) u.1 =
    evenSpin (normalizedHeight (periodicLift ω.1.1)) u.1
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_flipSecond]
  change signPow ((negateResidue n y (zeroWindingHeight ω.1) u.1) / 2) =
    signPow (((zeroWindingHeight ω.1).1.1 u.1) / 2)
  rw [negateResidue, if_neg (vertexMod_even_ne_odd hn hy u.2)]

/-- Every selected-measurable cylinder is invariant under the first actual
flip on the finite flat-star slice. -/
lemma mem_periodicLift_flipFirst_iff {n : ℕ} [NeZero n]
    (hn : Even n) {x : Lattice} (hx : OddFace x) {y : Lattice}
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (ω : TwoFlatStarEnvironment n x y) :
    periodicLift (flipFirst n ω).1.1 ∈ A ↔ periodicLift ω.1.1 ∈ A :=
  E3Integrity.mem_of_selectedField_eq hA
    (selectedField_periodicLift_flipFirst hn hx ω)

/-- Every selected-measurable cylinder is invariant under the second flip. -/
lemma mem_periodicLift_flipSecond_iff {n : ℕ} [NeZero n]
    (hn : Even n) {x y : Lattice} (hy : OddFace y)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (ω : TwoFlatStarEnvironment n x y) :
    periodicLift (flipSecond n ω).1.1 ∈ A ↔ periodicLift ω.1.1 ∈ A :=
  E3Integrity.mem_of_selectedField_eq hA
    (selectedField_periodicLift_flipSecond hn hy ω)

/-- Mask a sign observable by a selected-field cylinder on the actual slice. -/
def selectedSignObservable {n : ℕ} [NeZero n] {x y : Lattice}
    (A : Set Environment)
    (F : TwoFlatStarEnvironment n x y → (Bool → Bool) → ℝ)
    (ω : TwoFlatStarEnvironment n x y) (ε : Bool → Bool) : ℝ :=
  if periodicLift ω.1.1 ∈ A then F ω ε else 0

lemma selectedSignObservable_flipFirst {n : ℕ} [NeZero n]
    (hn : Even n) {x : Lattice} (hx : OddFace x) {y : Lattice}
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (F : TwoFlatStarEnvironment n x y → (Bool → Bool) → ℝ)
    (hF : ∀ ω ε, F (flipFirst n ω) ε = F ω ε) (ω ε) :
    selectedSignObservable A F (flipFirst n ω) ε =
      selectedSignObservable A F ω ε := by
  rw [selectedSignObservable, selectedSignObservable,
    mem_periodicLift_flipFirst_iff hn hx hA]
  by_cases hmem : periodicLift ω.1.1 ∈ A
  · simp only [hmem, if_true, hF]
  · simp [hmem]

lemma selectedSignObservable_flipSecond {n : ℕ} [NeZero n]
    (hn : Even n) {x y : Lattice} (hy : OddFace y)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (F : TwoFlatStarEnvironment n x y → (Bool → Bool) → ℝ)
    (hF : ∀ ω ε, F (flipSecond n ω) ε = F ω ε) (ω ε) :
    selectedSignObservable A F (flipSecond n ω) ε =
      selectedSignObservable A F ω ε := by
  rw [selectedSignObservable, selectedSignObservable,
    mem_periodicLift_flipSecond_iff hn hy hA]
  by_cases hmem : periodicLift ω.1.1 ∈ A
  · simp only [hmem, if_true, hF]
  · simp [hmem]

/-- **Pinned local E3 on the actual flat-star slice.** For every real sign
observable with flip-invariant coefficients and every selected-measurable
cylinder, actual physical signs integrate to their full independent fair
average. The two displayed functions are integrable, so this identity cannot
be satisfied through Lean's default zero for a non-integrable fair side. -/
theorem integral_flatPair_selected_signObservable {n : ℕ} [NeZero n]
    (hn : Even n) {x : Lattice} (hx : OddFace x) {y : Lattice} (hy : OddFace y)
    [Nonempty (TwoFlatStarEnvironment n x y)]
    [MeasurableSpace (TwoFlatStarEnvironment n x y)]
    [MeasurableSingletonClass (TwoFlatStarEnvironment n x y)]
    (F : TwoFlatStarEnvironment n x y → (Bool → Bool) → ℝ)
    (hFfirst : ∀ ω ε, F (flipFirst n ω) ε = F ω ε)
    (hFsecond : ∀ ω ε, F (flipSecond n ω) ε = F ω ε)
    (A : Set Environment) (hA : MeasurableSet[selectedGeometrySigma] A) :
    Integrable
        (fun ω => selectedSignObservable A F ω (physicalSign n ω))
        (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure ∧
      Integrable
        (fun ω => if periodicLift ω.1.1 ∈ A then (𝔼 ε : Bool → Bool, F ω ε) else 0)
        (PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure ∧
      (∫ ω, selectedSignObservable A F ω (physicalSign n ω)
          ∂(PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure) =
        ∫ ω, (if periodicLift ω.1.1 ∈ A then
          (𝔼 ε : Bool → Bool, F ω ε) else 0)
          ∂(PMF.uniformOfFintype (TwoFlatStarEnvironment n x y)).toMeasure := by
  let D := twoFlatStarSignData n x y
  have hG : ∀ i ω ε, selectedSignObservable A F (D.flip i ω) ε =
      selectedSignObservable A F ω ε := by
    intro i ω ε
    cases i
    · exact selectedSignObservable_flipSecond hn hy hA F hFsecond ω ε
    · exact selectedSignObservable_flipFirst hn hx hA F hFfirst ω ε
  have havg (ω : TwoFlatStarEnvironment n x y) :
      (𝔼 ε : Bool → Bool, selectedSignObservable A F ω ε) =
        if periodicLift ω.1.1 ∈ A then (𝔼 ε : Bool → Bool, F ω ε) else 0 := by
    by_cases hmem : periodicLift ω.1.1 ∈ A <;>
      simp [selectedSignObservable, hmem]
  have h := integral_signObservable_of_flip_invariant D
    (selectedSignObservable A F) hG
  simp_rw [havg] at h
  simpa only [D, twoFlatStarSignData_sign_apply, selectedSignObservable] using h


/-! ## Literal physical-component dictionary on the flat pair -/

/-- Both marked flat stars are good: their literal complementary components
are singletons. -/
lemma goodSeeds_flatPair {n : ℕ} [NeZero n]
    {x : Lattice} (hx : OddFace x) {y : Lattice} (hy : OddFace y)
    (ω : TwoFlatStarEnvironment n x y) :
    GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} (periodicLift ω.1.1) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · change (complementComponent (normalizedHeight (periodicLift ω.1.1)) x).Finite
    rw [normalizedHeight_periodicLift_eq_zeroWindingHeight]
    exact flatStar_finiteComponent ω.2.1
  · change (complementComponent (normalizedHeight (periodicLift ω.1.1)) y).Finite
    rw [normalizedHeight_periodicLift_eq_zeroWindingHeight]
    exact flatStar_finiteComponent ω.2.2.1

/-- A flat-star mark is the only marked representative of its physical
component. This holds on any finite marked cylinder containing that mark. -/
lemma physicalComponent_eq_singleton_of_flatStar
    {s : Finset OddFaceIndex} {ω : Environment} {hgood : GoodSeeds s ω}
    (i : s) (hs : FlatStarAt (normalizedHeight ω) i.1.1) :
    physicalComponent hgood i = {i.1} := by
  ext j
  constructor
  · intro hj
    have hjmem : j.1 ∈ complementComponent (normalizedHeight ω) i.1.1 :=
      (SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) j).mp hj
    rw [complementComponent_eq_singleton_of_flatStar hs] at hjmem
    exact Finset.mem_singleton.mpr (Subtype.ext (Set.mem_singleton_iff.mp hjmem))
  · intro hj
    have hji : j = i.1 := Finset.mem_singleton.mp hj
    subst j
    apply (SaturatedActualPhase.mem_componentSeeds i.1.2 (hgood i.1 i.2) i.1).mpr
    rw [complementComponent_eq_singleton_of_flatStar hs]
    exact Set.mem_singleton i.1.1

/-- The actual sign at a marked component index is the sign read at that
mark; this is the Boolean form of the existing spin consistency identity. -/
lemma actualComponentSigns_componentIndex_bool
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (i : s) :
    actualComponentSigns hgood (componentIndex hgood i) =
      HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) i.1.1) := by
  have hspin := spin_actualComponentSigns_componentIndex hgood i
  rcases oddSpin_eq_or (normalizedHeight ω) i.1.1 with hi | hi
  · have hb : HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) i.1.1) = true := by
      simp [HeightEnsemble.spinBool, hi]
    rw [hb]
    rw [hi] at hspin
    cases ha : actualComponentSigns hgood (componentIndex hgood i) <;>
      simp [ha, ComponentSigns.spin] at hspin ⊢ <;> norm_num at hspin
  · have hb : HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) i.1.1) = false := by
      simp [HeightEnsemble.spinBool, hi]
    rw [hb]
    rw [hi] at hspin
    cases ha : actualComponentSigns hgood (componentIndex hgood i) <;>
      simp [ha, ComponentSigns.spin] at hspin ⊢ <;> norm_num at hspin

/-- On the actual flat pair, the first physical-component coordinate coincides
with the first Boolean coordinate used by `physicalSign`. -/
lemma actualComponentSigns_flatPair_first {n : ℕ} [NeZero n]
    {x : Lattice} (hx : OddFace x) {y : Lattice} (hy : OddFace y)
    (ω : TwoFlatStarEnvironment n x y)
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} (periodicLift ω.1.1))
    (i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex))
    (hi : i.1 = ⟨x, hx⟩) :
    actualComponentSigns hgood (componentIndex hgood i) = physicalSign n ω true := by
  rw [actualComponentSigns_componentIndex_bool, hi,
    normalizedHeight_periodicLift_eq_zeroWindingHeight]
  rfl

/-- The second coordinate has the same literal physical identification. -/
lemma actualComponentSigns_flatPair_second {n : ℕ} [NeZero n]
    {x : Lattice} (hx : OddFace x) {y : Lattice} (hy : OddFace y)
    (ω : TwoFlatStarEnvironment n x y)
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} (periodicLift ω.1.1))
    (i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex))
    (hi : i.1 = ⟨y, hy⟩) :
    actualComponentSigns hgood (componentIndex hgood i) = physicalSign n ω false := by
  rw [actualComponentSigns_componentIndex_bool, hi,
    normalizedHeight_periodicLift_eq_zeroWindingHeight]
  rfl

end

end SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3
