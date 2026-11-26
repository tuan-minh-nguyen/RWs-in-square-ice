import SquareIce.Components.CompatibleSquareIceSignCovariance
import Mathlib.MeasureTheory.Measure.Count

/-!
# Non-vacuous conditional sign laws

The cited physical-component E3 interface integrates bounded observables on
selected-field events.  A Bochner integral of a non-integrable function is
zero by definition.  This file isolates the resulting input-integrity issue
and the precise measurability hypothesis which removes it.

The counterexample is deliberately abstract: it is not proposed as a square
ice model or as a source of fair signs.  It matches the logical shape of one
bounded sign observable and shows that integrability of only its actual-sign
value cannot exclude a default-valued fair-average integral.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity

noncomputable section

section TrivialObservation

local instance : MeasurableSpace Bool := ⊥

/-- A probability measure charging both points while the observation sigma
algebra contains only the empty and universal sets. -/
def twoPointProbability : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure twoPointProbability where
  measure_univ := by
    rw [twoPointProbability, Measure.smul_apply, Measure.count_univ,
      ENat.card_eq_coe_fintype_card]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

/-- The non-measurable geometry modulation in the counterexample. -/
def badGeometry : Bool → ℝ := fun b => if b then 1 else -1

/-- One bounded observable on one Boolean sign.  The actual sign is `false`,
so its actual-sign evaluation vanishes. -/
def badObservable (ω : Bool) (ε : Bool) : ℝ :=
  if ε then 2 * badGeometry ω else 0

/-- Its uniform sign average is the non-measurable modulation, not zero. -/
def badFairAverage (ω : Bool) : ℝ :=
  (𝔼 ε : Bool, badObservable ω ε)

lemma badObservable_actual (ω : Bool) : badObservable ω false = 0 := by
  simp [badObservable]

lemma badFairAverage_eq_badGeometry (ω : Bool) :
    badFairAverage ω = badGeometry ω := by
  rw [badFairAverage, Fintype.expect_eq_sum_div_card]
  cases ω <;> norm_num [badObservable, badGeometry]

lemma abs_badGeometry (ω : Bool) : |badGeometry ω| = 1 := by
  cases ω <;> simp [badGeometry]

lemma abs_badObservable_le (ω : Bool) (ε : Bool) :
    |badObservable ω ε| ≤ 2 := by
  cases ε <;> simp [badObservable, abs_badGeometry]

lemma badGeometry_ne : badGeometry false ≠ badGeometry true := by
  norm_num [badGeometry]

lemma not_aestronglyMeasurable_badGeometry_count :
    ¬ AEStronglyMeasurable badGeometry (Measure.count : Measure Bool) := by
  intro h
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp h.stronglyMeasurable_mk
  have hae : badGeometry =ᵐ[Measure.count] h.mk badGeometry := h.ae_eq_mk
  have hae' := (Measure.ae_count_iff).mp hae
  apply badGeometry_ne
  calc
    badGeometry false = h.mk badGeometry false := hae' false
    _ = c := congrFun hc false
    _ = h.mk badGeometry true := (congrFun hc true).symm
    _ = badGeometry true := (hae' true).symm

lemma not_aestronglyMeasurable_badGeometry :
    ¬ AEStronglyMeasurable badGeometry twoPointProbability := by
  intro h
  apply not_aestronglyMeasurable_badGeometry_count
  refine ⟨h.mk badGeometry, h.stronglyMeasurable_mk, ?_⟩
  have hmk := h.ae_eq_mk
  unfold twoPointProbability at hmk
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  exact (Measure.ae_ennreal_smul_measure_iff hc).mp hmk

lemma not_integrable_badFairAverage :
    ¬ Integrable badFairAverage twoPointProbability := by
  intro h
  apply not_aestronglyMeasurable_badGeometry
  have heq : badFairAverage = badGeometry := funext badFairAverage_eq_badGeometry
  rw [← heq]
  exact h.aestronglyMeasurable

/-- The exact default-zero obstruction: the actual observable is integrable
and both displayed integrals vanish, although the fair average is not
integrable and takes the nonzero value `-1` at `false`. -/
theorem default_zero_counterexample :
    (∀ ω ε, |badObservable ω ε| ≤ 2) ∧
    Integrable (fun ω => badObservable ω false) twoPointProbability ∧
    (∫ ω, badObservable ω false ∂twoPointProbability) =
      (∫ ω, badFairAverage ω ∂twoPointProbability) ∧
    ¬ Integrable badFairAverage twoPointProbability ∧
    badFairAverage false ≠ 0 := by
  have hactual : (fun ω => badObservable ω false) = (fun _ => (0 : ℝ)) := by
    funext ω
    exact badObservable_actual ω
  refine ⟨abs_badObservable_le, ?_, ?_, not_integrable_badFairAverage, ?_⟩
  · rw [hactual]
    exact integrable_const 0
  · rw [hactual, integral_zero, integral_undef not_integrable_badFairAverage]
  · rw [badFairAverage_eq_badGeometry]
    norm_num [badGeometry]

end TrivialObservation

/-! ## Actual selected geometry and component flips -/

private lemma eqvGen_mono {α : Type*} {r q : α → α → Prop}
    (hrq : ∀ x y, r x y → q x y) {x y : α} (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen q x y := by
  induction hxy with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hrq x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

private lemma complementComponent_eq_of_oddOpenStep_iff {h k : Lattice → ℤ}
    (hrel : ∀ v w, OddOpenStep h v w ↔ OddOpenStep k v w) (seed : Lattice) :
    complementComponent h seed = complementComponent k seed := by
  ext v
  change Relation.EqvGen (OddOpenStep h) seed v ↔ Relation.EqvGen (OddOpenStep k) seed v
  exact ⟨eqvGen_mono (fun x y hxy => (hrel x y).mp hxy),
    eqvGen_mono (fun x y hxy => (hrel x y).mpr hxy)⟩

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
  apply complementComponent_eq_of_oddOpenStep_iff _ seed
  exact oddOpenStep_eq_of_selectedField_eq h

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

/-- The actual component flip leaves the complete selected field unchanged. -/
lemma selectedField_environmentComponentFlip (ω : Environment) {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    selectedField (environmentComponentFlip ω hseed hC) = selectedField ω := by
  funext u
  change evenSpin (normalizedHeight (environmentComponentFlip ω hseed hC)) u.1 =
    evenSpin (normalizedHeight ω) u.1
  rw [normalizedHeight_environmentComponentFlip ω hseed hC]
  exact evenSpin_componentFlip (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hseed hC u.2

/-- Agreement geometry is preserved by the actual flip, at every seed and not
only at the flipped seed. -/
lemma complementComponent_environmentComponentFlip (ω : Environment)
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (other : Lattice) :
    complementComponent (normalizedHeight (environmentComponentFlip ω hseed hC)) other =
      complementComponent (normalizedHeight ω) other := by
  rw [normalizedHeight_environmentComponentFlip ω hseed hC]
  apply complementComponent_eq_of_oddOpenStep_iff _ other
  intro v w
  exact oddOpenStep_componentFlip_iff (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hseed hC v w

/-- Consequently a real component flip preserves every finite marked good
cylinder, rather than merely the component being reversed. -/
lemma goodSeeds_environmentComponentFlip (ω : Environment) {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (s : Finset OddFaceIndex) :
    GoodSeeds s (environmentComponentFlip ω hseed hC) ↔ GoodSeeds s ω := by
  apply goodSeeds_iff_of_selectedField_eq _ s
  exact selectedField_environmentComponentFlip ω hseed hC

/-- Membership of any selected-measurable event depends only on the selected
field; no enlargement of the conditioning sigma algebra is involved. -/
lemma mem_of_selectedField_eq {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) {ω η : Environment}
    (h : selectedField ω = selectedField η) : ω ∈ A ↔ η ∈ A := by
  obtain ⟨B, hB, rfl⟩ := hA
  change selectedField ω ∈ B ↔ selectedField η ∈ B
  rw [h]

/-- Therefore every selected-measurable test event is literally invariant
under an actual component flip. -/
lemma mem_environmentComponentFlip_iff {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) (ω : Environment)
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    environmentComponentFlip ω hseed hC ∈ A ↔ ω ∈ A := by
  exact mem_of_selectedField_eq hA
    (selectedField_environmentComponentFlip ω hseed hC)

/-- A bounded fair average is genuinely integrable as soon as its required
almost-everywhere strong measurability is supplied.  This applies verbatim on
every selected-event restriction in the E3 clause. -/
lemma integrable_fairAverage_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → ℝ} {K : ℝ}
    (hG : AEStronglyMeasurable G μ) (hbound : ∀ ω, |G ω| ≤ K) :
    Integrable G μ := by
  apply Integrable.of_bound hG K
  exact ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hbound ω)

/-- Non-vacuous form of one E3 fair-sign integral, with precisely the missing
fair-side measurability premise made explicit. -/
theorem fair_sign_observable_nonvacuous {D : SquareIce.InfiniteVolume.StationaryModel}
    (S : E3PhysicalComponentSignInput D)
    (s : Finset OddFaceIndex)
    (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ)
    (K : ℝ)
    (hbound : ∀ {ω : Environment}
      (h : GoodSeeds s ω) ε, |F h ε| ≤ K)
    (A : Set Environment) (hA : MeasurableSet[selectedGeometrySigma] A)
    (hint : Integrable
      (fun ω => if h : GoodSeeds s ω then
        F h (actualComponentSigns h) else 0)
      (D.π.restrict A))
    (hfair : AEStronglyMeasurable
      (fun ω => if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0) (D.π.restrict A)) :
    Integrable
      (fun ω => if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0) (D.π.restrict A) ∧
    (∫ ω in A, if h : GoodSeeds s ω then
        F h (actualComponentSigns h) else 0 ∂D.π) =
      ∫ ω in A, if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0 ∂D.π := by
  have hK : ∀ ω, |(if h : GoodSeeds s ω then
      (𝔼 ε : physicalComponents s h → Bool, F h ε)
      else 0)| ≤ max K 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      apply le_trans _ (le_max_left K 0)
      exact (Finset.abs_expect_le Finset.univ _).trans
        (Finset.expect_le Finset.univ_nonempty (fun ε _ => hbound h ε))
    · rw [dif_neg h, abs_zero]
      exact le_max_right K 0
  have hInt := integrable_fairAverage_of_bound hfair hK
  exact ⟨hInt, S.fair_sign_observable s F K (fun h ε => hbound h ε) A hA hint⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
