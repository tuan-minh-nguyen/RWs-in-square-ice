import SquareIce.Components.CoherentE3Consumer
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Exact marked sign-vector laws on a supplied full-plane model

This module turns the repaired coherent E3 interface into an explicit
conditional sign-vector law on varying finite physical-component partitions.
Duplicate marks are handled by a compatibility predicate: an incompatible
prescription has probability zero, while a compatible one has exactly one
extension to the component partition and hence fair mass `2^(-k)`.

The law of the full-plane environment and the coherent E3 input remain explicit
hypotheses.  No torus limit, DLR theorem, radius estimate or new stationary
model is supplied here.  The crossing/radius input is used only for the final
simultaneous finite-component AE statement.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw

open CoherentE3 ComponentNormalized SquareIce.TorusLimit

noncomputable section

/-- A target on odd-face marks assigns the same bit to every two marks of one
physical component. -/
def MarkSignCompatible {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (σ : s → Bool) : Prop :=
  ∀ i j : s, componentIndex hgood i = componentIndex hgood j → σ i = σ j

/-- A component sign vector matches a prescribed target on every mark. -/
def MarkSignMatch {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (σ : s → Bool)
    (ε : physicalComponents s hgood → Bool) : Prop :=
  ∀ i : s, ε (componentIndex hgood i) = σ i

/-- Every physical component in the marked partition has a marked
representative. -/
theorem componentIndex_surjective {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) :
    Function.Surjective (componentIndex hgood) := by
  intro c
  refine ⟨componentRepresentative hgood c, Subtype.ext ?_⟩
  exact physicalComponent_componentRepresentative hgood c

/-- There is at most one extension of a target from the marks to all physical
components. -/
theorem MarkSignMatch_unique {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (σ : s → Bool)
    {ε τ : physicalComponents s hgood → Bool}
    (hε : MarkSignMatch hgood σ ε) (hτ : MarkSignMatch hgood σ τ) : ε = τ := by
  funext c
  obtain ⟨i, rfl⟩ := componentIndex_surjective hgood c
  exact (hε i).trans (hτ i).symm

/-- Compatibility is exactly the condition needed to extend a mark target to a
component sign vector. -/
theorem exists_markSignMatch_iff {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (σ : s → Bool) :
    (∃ ε, MarkSignMatch hgood σ ε) ↔ MarkSignCompatible hgood σ := by
  constructor
  · rintro ⟨ε, hε⟩ i j hij
    rw [← hε i, ← hε j, hij]
  · intro hσ
    refine ⟨fun c => σ (componentRepresentative hgood c), ?_⟩
    intro i
    let j := componentRepresentative hgood (componentIndex hgood i)
    have hji : componentIndex hgood j = componentIndex hgood i := by
      apply Subtype.ext
      exact physicalComponent_componentRepresentative hgood (componentIndex hgood i)
    exact hσ j i hji

/-- The bounded coherent indicator of a prescribed sign vector on marks. -/
noncomputable def markSignObservable {s : Finset OddFaceIndex} (σ : s → Bool) :
    CoherentE3.SelectedSignObservable s 1 where
  apply _hgood ε := if MarkSignMatch _hgood σ ε then 1 else 0
  bounded _hgood ε := by
    split_ifs <;> simp
  coherent := by
    intro ω η hω hη hgeom ε
    have hforward (hm : MarkSignMatch hω σ ε) :
        MarkSignMatch hη σ
          (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) := by
      intro i
      rw [transportSigns_componentIndex hgeom hω hη ε i]
      exact hm i
    have hbackward
        (hm : MarkSignMatch hη σ
          (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε)) :
        MarkSignMatch hω σ ε := by
      intro i
      have hi := hm i
      rw [transportSigns_componentIndex hgeom hω hη ε i] at hi
      exact hi
    by_cases hm : MarkSignMatch hω σ ε
    · simp only [hm, hforward hm, if_true]
    · have hn : ¬ MarkSignMatch hη σ
          (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) :=
        fun h => hm (hbackward h)
      simp only [hm, hn, if_false]

/-- Exact finite fair average of a mark sign-vector indicator.  There is one
matching vector in the compatible case and none otherwise. -/
theorem expect_markSignObservable {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (σ : s → Bool) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (markSignObservable σ).apply hgood ε) =
    if MarkSignCompatible hgood σ then
      (2 ^ Fintype.card (physicalComponents s hgood) : ℝ)⁻¹ else 0 := by
  classical
  by_cases hσ : MarkSignCompatible hgood σ
  · rw [if_pos hσ]
    obtain ⟨ε₀, hε₀⟩ := (exists_markSignMatch_iff hgood σ).mpr hσ
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : (∑ ε : physicalComponents s hgood → Bool,
        (markSignObservable σ).apply hgood ε) = 1 := by
      calc
        _ = (markSignObservable σ).apply hgood ε₀ := by
          apply Finset.sum_eq_single ε₀
          · intro ε _hε hne
            have hnm : ¬ MarkSignMatch hgood σ ε := by
              intro hε
              exact hne (MarkSignMatch_unique hgood σ hε hε₀)
            simp only [markSignObservable, hnm, if_false]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        _ = 1 := by simp only [markSignObservable, hε₀, if_true]
    rw [hsum, Fintype.card_fun, Fintype.card_bool]
    simp only [Nat.cast_pow, Nat.cast_ofNat, one_div]
  · rw [if_neg hσ]
    have hnone : ¬ ∃ ε, MarkSignMatch hgood σ ε :=
      (exists_markSignMatch_iff hgood σ).not.mpr hσ
    apply Finset.expect_eq_zero
    intro ε _hε
    have hnm : ¬ MarkSignMatch hgood σ ε := fun hε => hnone ⟨ε, hε⟩
    simp only [markSignObservable, hnm, if_false]

/-- The actual signs at the marked odd faces. -/
def ActualMarkSigns {s : Finset OddFaceIndex} (σ : s → Bool)
    (ω : Environment) : Prop :=
  ∀ i : s, HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) i.1.1) = σ i

/-- The explicit good-cylinder/sign-vector event whose fair conditional weight
is computed by `expect_markSignObservable`. -/
def MarkedSignEvent {s : Finset OddFaceIndex} (σ : s → Bool) : Set Environment :=
  {ω | GoodSeeds s ω ∧ ActualMarkSigns σ ω}

/-- The actual-observable indicator is exactly the explicit marked sign event. -/
theorem actual_markSignObservable {s : Finset OddFaceIndex} (σ : s → Bool)
    (ω : Environment) :
    (if h : GoodSeeds s ω then
      (markSignObservable σ).apply h (actualComponentSigns h) else 0) =
    if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 := by
  by_cases hg : GoodSeeds s ω
  · rw [dif_pos hg]
    have hiff : MarkSignMatch hg σ (actualComponentSigns hg) ↔
        ω ∈ MarkedSignEvent σ := by
      constructor
      · intro hm
        refine ⟨hg, ?_⟩
        intro i
        exact (PinnedE3.actualComponentSigns_componentIndex_bool hg i).symm.trans
          (hm i)
      · intro hm i
        exact (PinnedE3.actualComponentSigns_componentIndex_bool hg i).trans
          (hm.2 i)
    by_cases hm : MarkSignMatch hg σ (actualComponentSigns hg)
    · have he : ω ∈ MarkedSignEvent σ := hiff.mp hm
      simp only [markSignObservable, hm, he, if_true]
    · have he : ω ∉ MarkedSignEvent σ := fun h => hm (hiff.mpr h)
      simp only [markSignObservable, hm, he, if_false]
  · have he : ω ∉ MarkedSignEvent σ := fun h => hg h.1
    simp only [hg, he, dif_neg, not_false_eq_true, if_false]


/-- A finite coordinate bound covering every marked finite component. -/
noncomputable def markedComponentRadius {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) : ℕ :=
  s.attach.sup fun i => finiteCoordinateBound (hgood i.1 i.2)

/-- Agreement on the enlarged marked-component box gives a good cylinder with
exactly the same complementary component at every mark. -/
theorem goodSeeds_and_complement_eq_of_agree_markedBox
    {s : Finset OddFaceIndex} {ω η : Environment} (hgood : GoodSeeds s ω)
    (hη : ∀ z ∈ boxFaces (markedComponentRadius hgood + 1),
      normalizedHeight η z = normalizedHeight ω z) :
    ∃ _hgoodη : GoodSeeds s η, ∀ i : s,
      complementComponent (normalizedHeight η) i.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 := by
  have hi (i : s) : ∃ hC : FiniteComponentAt i.1.1 η,
      complementComponent (normalizedHeight η) i.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 := by
    let hCω := hgood i.1 i.2
    have hRi : finiteCoordinateBound hCω ≤ markedComponentRadius hgood := by
      exact Finset.le_sup (f := fun j : s => finiteCoordinateBound (hgood j.1 j.2))
        (Finset.mem_attach s i)
    have hRiZ : (finiteCoordinateBound hCω : ℤ) ≤ (markedComponentRadius hgood : ℤ) := by
      exact_mod_cast hRi
    have hbox : ContainedInBox (markedComponentRadius hgood)
        (complementComponent (normalizedHeight ω) i.1.1) := by
      intro z hz
      obtain ⟨h1, h2⟩ := containedInBox_finiteCoordinateBound hCω z hz
      exact ⟨h1.trans hRiZ, h2.trans hRiZ⟩
    have hcomp : complementComponent (normalizedHeight η) i.1.1 =
        complementComponent (normalizedHeight ω) i.1.1 := by
      apply complementComponent_eq_of_agree_on_box hCω _ hbox
      intro z hz
      exact (hη z hz).symm
    have hCη : FiniteComponentAt i.1.1 η := by
      change (complementComponent (normalizedHeight η) i.1.1).Finite
      rw [hcomp]
      exact hCω
    exact ⟨hCη, hcomp⟩
  choose hC hcomp using hi
  exact ⟨fun i hi => hC ⟨i, hi⟩, hcomp⟩

/-- Equality of the complementary components at corresponding marks identifies
their sets of odd-face representatives. -/
theorem physicalComponent_eq_of_complement_eq
    {s : Finset OddFaceIndex} {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i : s)
    (hc : complementComponent (normalizedHeight η) i.1.1 =
      complementComponent (normalizedHeight ω) i.1.1) :
    physicalComponent hω i = physicalComponent hη i := by
  unfold physicalComponent
  ext j
  rw [SaturatedActualPhase.mem_componentSeeds i.1.2 (hω i.1 i.2) j,
    SaturatedActualPhase.mem_componentSeeds i.1.2 (hη i.1 i.2) j, hc]

/-- Two, possibly different, marked representatives have identified physical
components whenever their underlying complementary components agree. -/
theorem physicalComponent_eq_of_complement_eq_of_marks
    {s : Finset OddFaceIndex} {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (i j : s)
    (hc : complementComponent (normalizedHeight η) j.1.1 =
      complementComponent (normalizedHeight ω) i.1.1) :
    physicalComponent hω i = physicalComponent hη j := by
  unfold physicalComponent
  ext k
  rw [SaturatedActualPhase.mem_componentSeeds i.1.2 (hω i.1 i.2) k,
    SaturatedActualPhase.mem_componentSeeds j.1.2 (hη j.1 j.2) k, hc]

/-- The entire varying physical-component partition is fixed by those
component equalities. -/
theorem physicalComponents_eq_of_complement_eq
    {s : Finset OddFaceIndex} {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hc : ∀ i : s, complementComponent (normalizedHeight η) i.1.1 =
      complementComponent (normalizedHeight ω) i.1.1) :
    physicalComponents s hω = physicalComponents s hη := by
  ext c
  simp only [physicalComponents, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (physicalComponent_eq_of_complement_eq hω hη i (hc i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, physicalComponent_eq_of_complement_eq hω hη i (hc i)⟩

/-- Component-index equality is preserved by corresponding component
 equalities. -/
theorem componentIndex_eq_iff_of_complement_eq
    {s : Finset OddFaceIndex} {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hc : ∀ i : s, complementComponent (normalizedHeight η) i.1.1 =
      complementComponent (normalizedHeight ω) i.1.1) (i j : s) :
    componentIndex hω i = componentIndex hω j ↔
      componentIndex hη i = componentIndex hη j := by
  constructor
  · intro hij
    apply Subtype.ext
    change physicalComponent hη i = physicalComponent hη j
    rw [← physicalComponent_eq_of_complement_eq hω hη i (hc i),
      ← physicalComponent_eq_of_complement_eq hω hη j (hc j)]
    exact congrArg Subtype.val hij
  · intro hij
    apply Subtype.ext
    change physicalComponent hω i = physicalComponent hω j
    rw [physicalComponent_eq_of_complement_eq hω hη i (hc i),
      physicalComponent_eq_of_complement_eq hω hη j (hc j)]
    exact congrArg Subtype.val hij

/-- Compatibility of a fixed target is invariant under corresponding component
 equalities. -/
theorem markSignCompatible_iff_of_complement_eq
    {s : Finset OddFaceIndex} {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (σ : s → Bool)
    (hc : ∀ i : s, complementComponent (normalizedHeight η) i.1.1 =
      complementComponent (normalizedHeight ω) i.1.1) :
    MarkSignCompatible hω σ ↔ MarkSignCompatible hη σ := by
  constructor
  · intro h i j hij
    exact h i j ((componentIndex_eq_iff_of_complement_eq hω hη hc i j).mpr hij)
  · intro h i j hij
    exact h i j ((componentIndex_eq_iff_of_complement_eq hω hη hc i j).mp hij)

/-- The stratum with a compatible target and exactly `n` physical components. -/
def FairStratum {s : Finset OddFaceIndex} (σ : s → Bool) (n : ℕ)
    (ω : Environment) : Prop :=
  ∃ hgood : GoodSeeds s ω, MarkSignCompatible hgood σ ∧
    Fintype.card (physicalComponents s hgood) = n

/-- Each fair stratum is positively persistent on a finite normalized-height
cylinder, hence Borel measurable. -/
theorem heightLocallyPersistent_fairStratum {s : Finset OddFaceIndex}
    (σ : s → Bool) (n : ℕ) : HeightLocallyPersistent (FairStratum σ n) := by
  intro ω hω
  obtain ⟨hgood, hσ, hcard⟩ := hω
  refine ⟨boxFaces (markedComponentRadius hgood + 1), fun η hη => ?_⟩
  obtain ⟨hgoodη, hc⟩ := goodSeeds_and_complement_eq_of_agree_markedBox hgood hη
  have hparts := physicalComponents_eq_of_complement_eq hgood hgoodη hc
  refine ⟨hgoodη, (markSignCompatible_iff_of_complement_eq hgood hgoodη σ hc).mp hσ, ?_⟩
  rw [← hparts]
  exact hcard

theorem measurableSet_fairStratum {s : Finset OddFaceIndex} (σ : s → Bool)
    (n : ℕ) : MeasurableSet {ω | FairStratum σ n ω} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_fairStratum σ n)

/-- Explicit fair mass of the marked sign event on one environment. -/
noncomputable def markSignFairAverage {s : Finset OddFaceIndex} (σ : s → Bool)
    (ω : Environment) : ℝ :=
  if h : GoodSeeds s ω then
    if MarkSignCompatible h σ then
      (2 ^ Fintype.card (physicalComponents s h) : ℝ)⁻¹ else 0
  else 0

/-- The fair average is a countable sum over its locally determined strata. -/
theorem markSignFairAverage_eq_tsum {s : Finset OddFaceIndex} (σ : s → Bool)
    (ω : Environment) :
    markSignFairAverage σ ω = ∑' n : ℕ,
      if FairStratum σ n ω then (2 ^ n : ℝ)⁻¹ else 0 := by
  classical
  by_cases hg : GoodSeeds s ω
  · rw [markSignFairAverage, dif_pos hg]
    by_cases hσ : MarkSignCompatible hg σ
    · rw [if_pos hσ]
      let n := Fintype.card (physicalComponents s hg)
      symm
      rw [tsum_eq_single n]
      · simp [FairStratum, hg, hσ, n]
      · intro m hmn
        have hm : ¬ FairStratum σ m ω := by
          rintro ⟨hg', hσ', hcard⟩
          have heq : hg' = hg := Subsingleton.elim _ _
          cases heq
          exact hmn hcard.symm
        simp only [hm, if_false]
    · rw [if_neg hσ]
      have hm (n : ℕ) : ¬ FairStratum σ n ω := by
        rintro ⟨hg', hσ', _⟩
        have heq : hg' = hg := Subsingleton.elim _ _
        cases heq
        exact hσ hσ'
      simp only [hm, if_false, tsum_zero]
  · rw [markSignFairAverage, dif_neg hg]
    have hm (n : ℕ) : ¬ FairStratum σ n ω := by
      rintro ⟨hg', _, _⟩
      exact hg hg'
    simp only [hm, if_false, tsum_zero]

/-- The explicit fair side is genuinely Borel measurable; the later integral
identity cannot be a default-zero equality of non-integrable functions. -/
theorem measurable_markSignFairAverage {s : Finset OddFaceIndex} (σ : s → Bool) :
    Measurable (markSignFairAverage σ) := by
  rw [show markSignFairAverage σ = fun ω => ∑' n : ℕ,
      if FairStratum σ n ω then (2 ^ n : ℝ)⁻¹ else 0 by
    funext ω
    exact markSignFairAverage_eq_tsum σ ω]
  apply Measurable.tsum
  intro n
  exact Measurable.ite (measurableSet_fairStratum σ n) measurable_const measurable_const

theorem abs_markSignFairAverage_le_one {s : Finset OddFaceIndex} (σ : s → Bool)
    (ω : Environment) : |markSignFairAverage σ ω| ≤ 1 := by
  rw [markSignFairAverage]
  split_ifs
  · rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ Fintype.card (physicalComponents s ‹GoodSeeds s ω›) : ℝ)⁻¹)]
    exact (inv_le_one₀ (by positivity : (0 : ℝ) <
      2 ^ Fintype.card (physicalComponents s ‹GoodSeeds s ω›))).mpr
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  · simpa only [abs_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
  · simpa only [abs_zero] using (zero_le_one : (0 : ℝ) ≤ 1)

/-- The fair side is integrable on every selected-event restriction. -/
theorem integrable_markSignFairAverage {D : StationaryModel}
    {s : Finset OddFaceIndex} (σ : s → Bool) (A : Set Environment) :
    Integrable (markSignFairAverage σ) (D.π.restrict A) := by
  apply Integrable.of_bound (measurable_markSignFairAverage σ).aestronglyMeasurable 1
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs] using abs_markSignFairAverage_le_one σ ω

/-- The good marked-cylinder event is measurable. -/
theorem measurableSet_goodSeeds_fullPlane (s : Finset OddFaceIndex) :
    MeasurableSet {ω : Environment | GoodSeeds s ω} := by
  rw [show {ω : Environment | GoodSeeds s ω} = ⋂ i : OddFaceIndex,
      ⋂ (_ : i ∈ s), {ω : Environment | FiniteComponentAt i.1 ω} by
    ext ω
    simp only [GoodSeeds, Set.mem_iInter, Set.mem_ofPred_eq]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_finiteComponentAt i.1

/-- The explicit actual marked sign-vector event is measurable. -/
theorem measurableSet_markedSignEvent {s : Finset OddFaceIndex} (σ : s → Bool) :
    MeasurableSet (MarkedSignEvent σ) := by
  have hsign : MeasurableSet {ω : Environment | ActualMarkSigns σ ω} := by
    rw [show {ω : Environment | ActualMarkSigns σ ω} = ⋂ i : s,
        {ω : Environment | HeightEnsemble.spinBool
          (oddSpin (normalizedHeight ω) i.1.1) = σ i} by
      ext ω
      simp only [ActualMarkSigns, Set.mem_iInter, Set.mem_ofPred_eq]]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_eq_fun
      ((measurable_of_countable HeightEnsemble.spinBool).comp
        (measurable_oddSpin_normalizedHeight i.1.1)) measurable_const
  exact (measurableSet_goodSeeds_fullPlane s).inter hsign

/-- The actual sign indicator is integrable on every selected-event
restriction. -/
theorem integrable_actual_markSignObservable {D : StationaryModel}
    {s : Finset OddFaceIndex} (σ : s → Bool) (A : Set Environment) :
    Integrable (fun ω => if h : GoodSeeds s ω then
      (markSignObservable σ).apply h (actualComponentSigns h) else 0)
      (D.π.restrict A) := by
  have hm : Measurable (fun ω => if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_markedSignEvent σ) measurable_const measurable_const
  rw [show (fun ω => if h : GoodSeeds s ω then
      (markSignObservable σ).apply h (actualComponentSigns h) else 0) =
      (fun ω => if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0) by
    funext ω
    exact actual_markSignObservable σ ω]
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [] with ω
  split_ifs <;> simp

/-- **Non-vacuous full-plane marked sign law.**  Under the repaired coherent
E3 input, the actual sign-vector indicator and its explicit fair weight are
both integrable on every selected-geometry event, and their integrals agree.
This is the exact conditional `2^(-k)` law on a varying physical partition,
including zero weight for incompatible duplicate marks. -/
theorem integral_marked_sign_fiber_nonvacuous {D : StationaryModel}
    (S : CoherentConsumer.CoherentE3Input D) {s : Finset OddFaceIndex}
    (σ : s → Bool) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    Integrable (fun ω => if h : GoodSeeds s ω then
        (markSignObservable σ).apply h (actualComponentSigns h) else 0)
        (D.π.restrict A) ∧
      Integrable (markSignFairAverage σ) (D.π.restrict A) ∧
      (∫ ω in A, if h : GoodSeeds s ω then
          (markSignObservable σ).apply h (actualComponentSigns h) else 0 ∂D.π) =
        ∫ ω in A, markSignFairAverage σ ω ∂D.π := by
  have ha := integrable_actual_markSignObservable (D := D) σ A
  have hf := integrable_markSignFairAverage (D := D) σ A
  refine ⟨ha, hf, ?_⟩
  calc
    _ = ∫ ω in A, if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool,
          (markSignObservable σ).apply h ε) else 0 ∂D.π :=
      S.fair_sign_observable s 1 (markSignObservable σ) A hA ha
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [markSignFairAverage]
      by_cases hg : GoodSeeds s ω
      · rw [dif_pos hg, dif_pos hg, expect_markSignObservable hg σ]
      · rw [dif_neg hg, dif_neg hg]

/-- Event-integral form of the same exact conditional sign-vector law. -/
theorem integral_markedSignEvent_eq_fair {D : StationaryModel}
    (S : CoherentConsumer.CoherentE3Input D) {s : Finset OddFaceIndex}
    (σ : s → Bool) (A : Set Environment)
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    (∫ ω in A, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂D.π) =
      ∫ ω in A, markSignFairAverage σ ω ∂D.π := by
  obtain ⟨_, _, h⟩ := integral_marked_sign_fiber_nonvacuous S σ A hA
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with ω
  exact (actual_markSignObservable σ ω).symm


/-- One common AE event on which every finite marked cylinder is good. -/
theorem ae_allFinite_goodSeeds_of_crossingArmTails (D : StationaryModel)
    (A : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D A) :
    ∀ᵐ ω ∂D.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
      ∀ s : Finset OddFaceIndex, GoodSeeds s ω := by
  filter_upwards [ae_allOddFacesFinite_of_crossingArmTails D A hradius] with ω hω
  exact ⟨hω, fun _s i _hi => hω i⟩

/-- **Conditional simultaneous full-plane law.**  On one supplied stationary
model, the radius/circuit input gives a common AE event for all finite marked
cylinders, while the repaired coherent E3 input gives the exact selected-event
sign-vector identity for every finite family.  Both inputs and the model are
shared; neither is asserted by this theorem. -/
theorem simultaneous_fullPlane_marked_sign_law (D : StationaryModel)
    (A : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D A)
    (S : CoherentConsumer.CoherentE3Input D) :
    (∀ᵐ ω ∂D.π, (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
      (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
        MeasurableSet[selectedGeometrySigma] B →
        (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂D.π) =
          ∫ ω in B, markSignFairAverage σ ω ∂D.π) := by
  refine ⟨ae_allFinite_goodSeeds_of_crossingArmTails D A hradius, ?_⟩
  intro s σ B hB
  exact integral_markedSignEvent_eq_fair S σ B hB

end

end SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw
