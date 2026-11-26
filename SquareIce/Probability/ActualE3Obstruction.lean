import SquareIce.Components.PinnedFlatStarE3
import SquareIce.TorusLimit.ZeroWindingFlatPairAtomicPositivity

/-!
# The literal unrestricted E3 premise fails on a charged physical sector

The observable below is bounded and integrable.  It is supported on the
all-plus flat-pair cylinder and multiplies its coefficient by one conditional
component sign.  Its actual integral is the positive mass of that cylinder,
while its independent fair average is identically zero.  Thus no positivity
or thermodynamic-limit input can repair the unrestricted quantifier in
`E3PhysicalComponentSignInput`: the observable coefficients themselves must
be flip-invariant (or, more generally, selected-field measurable).
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge.CompatibleO1.SelectedFieldE3

open Components InfiniteVolume
open ComponentConditionalOrthogonality
open TorusLimit TorusLimit.FlatStar
open PinnedE3

noncomputable section

set_option maxHeartbeats 400000

/-- The all-plus physical sign vector on a Boolean-indexed pair. -/
def plusPair : Bool → Bool := fun _ => true

/-- Good marks at two flat stars in an arbitrary full-plane environment. -/
lemma goodSeeds_of_flatPairAtHeight {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) {ω : Environment}
    (hflat : FlatPairAtHeight (normalizedHeight ω) x y) :
    GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact flatStar_finiteComponent hflat.1
  · exact flatStar_finiteComponent hflat.2

/-- The charged all-plus flat-pair coefficient used in the obstruction. -/
def allPlusFlatPair (x y : Lattice) (ω : Environment) : Prop :=
  FlatPairAtHeight (normalizedHeight ω) x y ∧
    PhysicalSignsAt (normalizedHeight ω) x y = plusPair

/-- A bounded sign observable on an arbitrary marked cylinder.  Its coefficient
inspects the actual flat-pair signs, so it is not selected-field coherent. -/
noncomputable def gatedModulatedSpinObservable (x y : Lattice)
    {s : Finset OddFaceIndex} (i : s) {ω : Environment}
    (hgood : GoodSeeds s ω) : (physicalComponents s hgood → Bool) → ℝ :=
  fun ε => if allPlusFlatPair x y ω then
    ComponentSigns.spin (ε (componentIndex hgood i)) else 0

lemma abs_gatedModulatedSpinObservable_le (x y : Lattice)
    {s : Finset OddFaceIndex} (i : s) {ω : Environment}
    (hgood : GoodSeeds s ω) (ε : physicalComponents s hgood → Bool) :
    |gatedModulatedSpinObservable x y i hgood ε| ≤ 1 := by
  unfold gatedModulatedSpinObservable
  by_cases h : allPlusFlatPair x y ω
  · rw [if_pos h]
    cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
  · simp [h]

/-- Its independent fair average is zero even before integrating. -/
lemma expect_gatedModulatedSpinObservable (x y : Lattice)
    {s : Finset OddFaceIndex} (i : s) {ω : Environment}
    (hgood : GoodSeeds s ω) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      gatedModulatedSpinObservable x y i hgood ε) = 0 := by
  unfold gatedModulatedSpinObservable
  by_cases h : allPlusFlatPair x y ω
  · simp only [h, if_true, ComponentSigns.expect_spin_eval]
  · simp [h]

/-- On actual signs the observable is precisely the indicator of the clopen
all-plus flat-pair event, whenever the tested mark is the first centre. -/
lemma gatedModulatedSpinObservable_actual (x y : Lattice)
    {s : Finset OddFaceIndex} (i : s) (hi : i.1.1 = x)
    {ω : Environment} (hgood : GoodSeeds s ω) :
    gatedModulatedSpinObservable x y i hgood (actualComponentSigns hgood) =
      (FlatSignedEvent x y plusPair).indicator 1 ω := by
  by_cases h : allPlusFlatPair x y ω
  · have hsign := congrFun h.2 true
    change HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) x) = true at hsign
    rw [gatedModulatedSpinObservable, if_pos h]
    have hmem : ω ∈ FlatSignedEvent x y plusPair := h
    rw [Set.indicator_of_mem hmem]
    change ComponentSigns.spin
      (actualComponentSigns hgood (componentIndex hgood i)) = 1
    rw [actualComponentSigns_componentIndex_bool, hi, hsign]
    simp [ComponentSigns.spin]
  · rw [gatedModulatedSpinObservable, if_neg h]
    have hn : ω ∉ FlatSignedEvent x y plusPair := h
    simp [Set.indicator, hn]

/-- **Concrete mathematical obstruction to the literal E3 record.**  Every
stationary model charging the all-plus flat-pair cylinder refutes the current
unrestricted `fair_sign_observable` field.  The left observable is genuinely
integrable and the right side is an actual integral of zero. -/
theorem not_E3PhysicalComponentSignInput_of_flatSigned_pos
    {D : StationaryModel} {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hpos : 0 < D.π.real (FlatSignedEvent x y plusPair)) :
    ¬ E3PhysicalComponentSignInput D := by
  let s : Finset OddFaceIndex := {⟨x, hx⟩, ⟨y, hy⟩}
  let i : s := ⟨⟨x, hx⟩, by simp [s]⟩
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    gatedModulatedSpinObservable x y i h
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ 1 := by
    intro ω h ε
    exact abs_gatedModulatedSpinObservable_le x y i h ε
  have hactual : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =
      (FlatSignedEvent x y plusPair).indicator 1 := by
    funext ω
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact gatedModulatedSpinObservable_actual x y i rfl hgood
    · rw [dif_neg hgood]
      have hn : ω ∉ FlatSignedEvent x y plusPair := by
        intro hmem
        apply hgood
        exact goodSeeds_of_flatPairAtHeight hx hy hmem.1
      simp [Set.indicator, hn]
  have hfair : (fun ω => if h : GoodSeeds s ω then
      (𝔼 ε : physicalComponents s h → Bool, F h ε) else 0) = fun _ => (0 : ℝ) := by
    funext ω
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      exact expect_gatedModulatedSpinObservable x y i hgood
    · rw [dif_neg hgood]
  intro S
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) (D.π.restrict Set.univ) := by
    rw [Measure.restrict_univ, hactual]
    exact (integrable_const (1 : ℝ)).indicator
      (isClopen_flatSignedEvent x y plusPair).1.measurableSet
  have hE := S.fair_sign_observable s F 1 hbound Set.univ
    MeasurableSet.univ hint
  rw [Measure.restrict_univ, hactual, hfair, integral_zero,
    integral_indicator_one (isClopen_flatSignedEvent x y plusPair).1.measurableSet] at hE
  exact (ne_of_gt hpos) hE

end

end SquareIce.ComponentBandBridge.CompatibleO1.SelectedFieldE3
