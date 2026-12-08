import SquareIce.TorusLimit.ExposedDomainStabilityObstruction
import SquareIce.TorusLimit.ZeroWindingParityExteriorRepresentative
import SquareIce.Components.FrozenResidual

set_option autoImplicit false
set_option warningAsError true

/-!
# A uniform legal-flip estimate on the exposed two-defect path fibre
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.TorusLimit.ExposedDefectUniformBlocker

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy

noncomputable section

local instance twoDefectNonemptyClient : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨twoDefectState⟩

/-- The real mass of an event on a uniform relation fibre is its indicator
expectation. -/
lemma measureReal_uniformRelationFiberLaw_eq_relationFiberExpectation
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (r : α → α → Prop) (hrefl : ∀ x, r x x) (x : α) (B : Set α) :
    (uniformRelationFiberLaw r hrefl x).toMeasure.real B =
      relationFiberExpectation r hrefl (fun y => if y ∈ B then (1 : ℝ) else 0) x := by
  rw [relationFiberExpectation]
  symm
  calc
    (∫ y, (if y ∈ B then (1 : ℝ) else 0) ∂(uniformRelationFiberLaw r hrefl x).toMeasure) =
        ∫ y, B.indicator 1 y ∂(uniformRelationFiberLaw r hrefl x).toMeasure := by
      congr 1
    _ = _ := integral_indicator_one (Set.toFinite B).measurableSet

/-- An involution preserving a uniform relation fibre and reversing an event
puts exactly half the fibre mass in that event. -/
theorem measureReal_uniformRelationFiberLaw_eq_half_of_involutive
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (T : α → α)
    (hT : Function.Involutive T) (x : α)
    (hrel : ∀ {y}, r x y → r x (T y)) (B : Set α)
    (hB : ∀ {y}, r x y → (T y ∈ B ↔ y ∉ B)) :
    (uniformRelationFiberLaw r hrefl x).toMeasure.real B = (1 : ℝ) / 2 := by
  let f : α → ℝ := fun y => if y ∈ B then 1 else 0
  have hcomp := relationFiberExpectation_comp_involutive hrefl T hT x hrel f
  have hcongr :
      relationFiberExpectation r hrefl (fun y => f (T y)) x =
        relationFiberExpectation r hrefl (fun y => 1 - f y) x := by
    apply relationFiberExpectation_congr_of_related hrefl x
    intro y hy
    by_cases hyB : y ∈ B
    · have hTB : T y ∉ B := by
        intro hmem
        exact (hB hy).mp hmem hyB
      simp [f, hyB, hTB]
    · have hTB : T y ∈ B := (hB hy).mpr hyB
      simp [f, hyB, hTB]
  have heq : relationFiberExpectation r hrefl f x =
      relationFiberExpectation r hrefl (fun y => 1 - f y) x :=
    hcomp.symm.trans hcongr
  have halgebra : relationFiberExpectation r hrefl (fun y => 1 - f y) x =
      1 - relationFiberExpectation r hrefl f x := by
    unfold relationFiberExpectation
    rw [integral_sub MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite]
    simp
  rw [halgebra] at heq
  rw [measureReal_uniformRelationFiberLaw_eq_relationFiberExpectation]
  change relationFiberExpectation r hrefl f x = (1 : ℝ) / 2
  linarith

/-- The legal exposed-start insertion transported to the original
both-zero-winding environment carrier. -/
noncomputable def exposedStartEnvironmentFlip (ω : ZeroWindingEnvironment 64) :
    ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 (legalFlip (zeroWindingHeight ω) exposedStart)

@[simp] lemma zeroWindingHeight_exposedStartEnvironmentFlip
    (ω : ZeroWindingEnvironment 64) :
    zeroWindingHeight (exposedStartEnvironmentFlip ω) =
      legalFlip (zeroWindingHeight ω) exposedStart := by
  exact zeroWindingHeight_environmentOfHeight 64 _

lemma exposedStartEnvironmentFlip_apply_of_not_mem
    (ω : ZeroWindingEnvironment 64)
    (hf : LegalCenter 64 (zeroWindingHeight ω) exposedStart) {x : Lattice}
    (hx : vertexMod 64 x ≠ vertexMod 64 exposedStart) :
    normalizedHeight (periodicLift (exposedStartEnvironmentFlip ω).1) x =
      normalizedHeight (periodicLift ω.1) x := by
  change (zeroWindingHeight (exposedStartEnvironmentFlip ω)).1.1 x =
    (zeroWindingHeight ω).1.1 x
  rw [zeroWindingHeight_exposedStartEnvironmentFlip]
  exact orbitFlip_apply_of_not_mem _ hf hx

lemma evenSpin_exposedStartEnvironmentFlip (ω : ZeroWindingEnvironment 64)
    (hf : LegalCenter 64 (zeroWindingHeight ω) exposedStart) :
    evenSpin (normalizedHeight (periodicLift (exposedStartEnvironmentFlip ω).1))
        exposedStart =
      -evenSpin (normalizedHeight (periodicLift ω.1)) exposedStart := by
  change evenSpin (zeroWindingHeight (exposedStartEnvironmentFlip ω)).1.1
      exposedStart = -evenSpin (zeroWindingHeight ω).1.1 exposedStart
  rw [zeroWindingHeight_exposedStartEnvironmentFlip]
  exact evenSpin_legalFlip _ hf

/-- The exposed start and second defect are both even, so no adjacent site of
the exposed-start orbit can belong to the second defect orbit. -/
lemma not_adjacent_of_exposedStart_negativeEnd {x y : Lattice}
    (hx : vertexMod 64 x = vertexMod 64 exposedStart)
    (hy : vertexMod 64 y = vertexMod 64 negativeEnd) : ¬ Adjacent x y := by
  intro hxy
  have hxe : EvenFace x :=
    (evenFace_vertexMod_iff (L := 64) (by decide) hx).mpr evenFace_exposedStart
  have hye : EvenFace y :=
    (evenFace_vertexMod_iff (L := 64) (by decide) hy).mpr evenFace_negativeEnd
  exact (not_evenFace_of_oddFace (oddFace_of_even_adjacent hxy hxe)) hye

/-- On the two-defect exterior, every neighbour of an exposed-start lift has
unit height. This gives both legality and frozen-exterior preservation. -/
lemma height_eq_one_of_sameTwoDefectExterior_adjacent
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η)
    {x y : Lattice} (hxy : Adjacent x y)
    (hx : vertexMod 64 x = vertexMod 64 exposedStart) :
    (zeroWindingHeight η).1.1 y = 1 := by
  have hyD : y ∉ defectDomain := by
    intro hy
    rcases hy with hy | hy
    · exact adjacent_not_same_orbit (zeroWindingHeight η) hxy hx hy
    · exact not_adjacent_of_exposedStart_negativeEnd hx hy hxy
  have hxe : EvenFace x :=
    (evenFace_vertexMod_iff (L := 64) (by decide) hx).mpr evenFace_exposedStart
  have hyo : OddFace y := oddFace_of_even_adjacent hxy hxe
  have hh : twoDefectHeight y = (zeroWindingHeight η).1.1 y := by
    simpa only [zeroWindingHeight_apply, normalizedHeight_twoDefectState] using
      (hrel y hyD).symm
  calc
    (zeroWindingHeight η).1.1 y = twoDefectHeight y := hh.symm
    _ = flatOddHeight y := twoDefectHeight_eq_flatOdd_outside hyD
    _ = 1 := by simp [flatOddHeight_apply, not_evenFace_of_oddFace hyo]

lemma legalCenter_exposedStart_of_sameTwoDefectExterior
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η) :
    LegalCenter 64 (zeroWindingHeight η) exposedStart := by
  refine ⟨vertexMod_zero_ne_exposedStart.symm, ?_⟩
  intro x y hxy hx
  have hy := height_eq_one_of_sameTwoDefectExterior_adjacent hrel hxy hx
  have ha := height_eq_one_of_sameTwoDefectExterior_adjacent hrel
    (x := exposedStart) (y := exposedStart + (1, 0)) (Or.inl rfl) rfl
  change (zeroWindingHeight η).1.1 y =
    (zeroWindingHeight η).1.1 (exposedStart + (1, 0))
  rw [hy, ha]

lemma sameTwoDefectExterior_exposedStartEnvironmentFlip
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η) :
    SameZeroWindingExterior defectDomain twoDefectState
      (exposedStartEnvironmentFlip η) := by
  have hf := legalCenter_exposedStart_of_sameTwoDefectExterior hrel
  apply sameZeroWindingExterior_trans hrel
  intro x hx
  apply exposedStartEnvironmentFlip_apply_of_not_mem η hf
  intro hxs
  exact hx (Or.inl hxs)

lemma exposedStartEnvironmentFlip_involutive_of_legal
    {η : ZeroWindingEnvironment 64}
    (hf : LegalCenter 64 (zeroWindingHeight η) exposedStart) :
    exposedStartEnvironmentFlip (exposedStartEnvironmentFlip η) = η := by
  apply (zeroWindingHeightEquiv 64).injective
  change zeroWindingHeight (exposedStartEnvironmentFlip
    (exposedStartEnvironmentFlip η)) = zeroWindingHeight η
  rw [zeroWindingHeight_exposedStartEnvironmentFlip,
    zeroWindingHeight_exposedStartEnvironmentFlip]
  exact legalFlip_legalFlip _ hf

lemma sameExterior_exposedStartEnvironmentFlip_of_legal
    (η : ZeroWindingEnvironment 64)
    (hf : LegalCenter 64 (zeroWindingHeight η) exposedStart) :
    SameZeroWindingExterior defectDomain η (exposedStartEnvironmentFlip η) := by
  intro x hx
  apply exposedStartEnvironmentFlip_apply_of_not_mem η hf
  intro hxs
  exact hx (Or.inl hxs)

lemma topPathPresent_exposedStartEnvironmentFlip_of_legal
    {η : ZeroWindingEnvironment 64}
    (hf : LegalCenter 64 (zeroWindingHeight η) exposedStart)
    (hp : topPathPresent η) : topPathPresent (exposedStartEnvironmentFlip η) := by
  exact topPathPresent_of_sameExterior
    (sameExterior_exposedStartEnvironmentFlip_of_legal η hf) hp

lemma topPathPresent_exposedStartEnvironmentFlip_iff_of_legal
    {η : ZeroWindingEnvironment 64}
    (hf : LegalCenter 64 (zeroWindingHeight η) exposedStart) :
    topPathPresent (exposedStartEnvironmentFlip η) ↔ topPathPresent η := by
  constructor
  · intro hp
    have hf' : LegalCenter 64 (zeroWindingHeight (exposedStartEnvironmentFlip η))
        exposedStart := by
      rw [zeroWindingHeight_exposedStartEnvironmentFlip]
      exact legalCenter_legalFlip _ hf
    have hp' := topPathPresent_exposedStartEnvironmentFlip_of_legal hf' hp
    rwa [exposedStartEnvironmentFlip_involutive_of_legal hf] at hp'
  · exact topPathPresent_exposedStartEnvironmentFlip_of_legal hf

lemma highestStartPrefix_singleton_of_topPathPresent
    {η : ZeroWindingEnvironment 64} (hp : topPathPresent η) :
    HighestStartPrefixFrom (normalizedHeight (periodicLift η.1)) 0 1 0 1 0 [1] := by
  have hone : HasCrossingAtStartIndex (normalizedHeight (periodicLift η.1))
      0 1 0 1 1 := hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex hp
  simp only [HighestStartPrefixFrom]
  refine ⟨by omega, by norm_num [orderedStartBound], hone, ?_, trivial⟩
  intro k hk0 hk1
  have hk : k = 0 := by omega
  subst k
  exact not_hasCrossingAtStartIndex_zero _ 1

/-- If a width-one start vertex lies on the exposed-start torus orbit, its
bounded start index is exactly three. -/
lemma eq_three_of_exposedStartOrbit_rectangleStartVertex {k : ℕ}
    (hk : k < orderedStartBound 1)
    (hm : vertexMod 64 (rectangleStartVertex 0 1 0 k) =
      vertexMod 64 exposedStart) : k = 3 := by
  have hm2 := congrArg Prod.snd hm
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (rectangleStartVertex 0 1 0 k).2 exposedStart.2 64).mp hm2
  norm_num [exposedStart, rectangleStartVertex, orderedStartBound] at hb hk ⊢
  omega

lemma rectangleStartVertex_not_mem_defectDomain_of_ne_three {k : ℕ}
    (hk : k < orderedStartBound 1) (hne : k ≠ 3) :
    rectangleStartVertex 0 1 0 k ∉ defectDomain := by
  intro hd
  rcases hd with hd | hd
  · exact hne (eq_three_of_exposedStartOrbit_rectangleStartVertex hk hd)
  · have hm1 := congrArg Prod.fst hd
    norm_num [negativeEnd, rectangleStartVertex, vertexMod] at hm1
    exact (by decide : (1 : ZMod 64) ≠ 2) hm1

/-- On the retained two-defect top-path fibre, the actual adaptive blocker is
exactly positivity of the exposed start. No next-event stability is used. -/
lemma adaptiveStartSideBlockData_zero_iff_exposedStart_positive
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η)
    (hp : topPathPresent η) :
    adaptiveStartSideBlockData (normalizedHeight (periodicLift η.1)) 0 1 0 0 ↔
      evenSpin (normalizedHeight (periodicLift η.1)) exposedStart = 1 := by
  let h := normalizedHeight (periodicLift η.1)
  have hpref : HighestStartPrefixFrom h 0 1 0 1 0 [1] :=
    highestStartPrefix_singleton_of_topPathPresent hp
  have hone : HasCrossingAtStartIndex h 0 1 0 1 1 := hpref.2.2.1
  have hm : HasOrderedCrossings h 0 1 0 1 1 :=
    hasOrderedCrossings_of_highestStartPrefixFrom hpref
  have hlen : 1 ≤ (highestStartObservation h 0 1 0 1).length :=
    (le_length_highestStartObservation_iff h 0 1 0 1 1).mpr hm
  have hget : (highestStartObservation h 0 1 0 1).getD 0 0 = 1 := by
    cases hl : highestStartObservation h 0 1 0 1 with
    | nil => rw [hl] at hlen; simp at hlen
    | cons a tail =>
      have hpobs : HighestStartPrefixFrom h 0 1 0 1 0 (a :: tail) := by
        rw [← hl]
        exact (highestStartObservation_spec h 0 1 0 1).2.1
      simp only [HighestStartPrefixFrom] at hpobs
      have ha_le : a ≤ 1 := by
        by_contra ha
        exact hpobs.2.2.2.1 1 (by omega) (by omega) hone
      have ha_ne : a ≠ 0 := by
        intro ha
        subst a
        exact not_hasCrossingAtStartIndex_zero h 1 hpobs.2.2.1
      have ha : a = 1 := by omega
      simp [ha]
  constructor
  · intro hB
    by_contra hn
    have hneg : evenSpin h exposedStart = -1 :=
      (evenSpin_eq_or h exposedStart).resolve_left hn
    have hneg3 : evenSpin h (rectangleStartVertex 0 1 0 3) = -1 := by
      simpa only [exposedStart, rectangleStartVertex] using hneg
    exact not_adaptiveStartSideBlockData_zero_of_one_and_negative_three hone hneg3 hB
  · intro hplus
    change 1 ≤ (highestStartObservation h 0 1 0 1).length ∧
      AllPositiveStartsFrom h 0 1 0
        ((highestStartObservation h 0 1 0 1).getD (2 * 0) 0 + 1)
    refine ⟨hlen, ?_⟩
    simp only [Nat.mul_zero, hget]
    intro k hk hkbound
    by_cases hk3 : k = 3
    · subst k
      simpa only [exposedStart, rectangleStartVertex] using hplus
    · have hvD := rectangleStartVertex_not_mem_defectDomain_of_ne_three hkbound hk3
      have hh : twoDefectHeight (rectangleStartVertex 0 1 0 k) =
          h (rectangleStartVertex 0 1 0 k) := by
        simpa only [h, zeroWindingHeight_apply, normalizedHeight_twoDefectState] using
          (hrel _ hvD).symm
      calc
        evenSpin h (rectangleStartVertex 0 1 0 k) =
            evenSpin twoDefectHeight (rectangleStartVertex 0 1 0 k) := by
          unfold evenSpin
          rw [hh]
        _ = evenSpin flatOddHeight (rectangleStartVertex 0 1 0 k) := by
          unfold evenSpin
          rw [twoDefectHeight_eq_flatOdd_outside hvD]
        _ = 1 := flatOdd_evenSpin_apply _

/-- The total exposed-start insertion is involutive on the whole actual
carrier. At an illegal centre it is the identity; at a legal centre it is the
usual two-step insertion. -/
lemma exposedStartEnvironmentFlip_involutive :
    Function.Involutive exposedStartEnvironmentFlip := by
  intro η
  by_cases hf : LegalCenter 64 (zeroWindingHeight η) exposedStart
  · exact exposedStartEnvironmentFlip_involutive_of_legal hf
  · have hfix : exposedStartEnvironmentFlip η = η := by
      apply (zeroWindingHeightEquiv 64).injective
      change zeroWindingHeight (exposedStartEnvironmentFlip η) = zeroWindingHeight η
      rw [zeroWindingHeight_exposedStartEnvironmentFlip]
      unfold legalFlip orbitFlip
      split_ifs with h
      · exact (hf h).elim
      · rfl
    exact (congrArg exposedStartEnvironmentFlip hfix).trans hfix

/-- Every member of the retained two-defect top-path fibre has the first odd
ordered crossing as well as the revealed path. -/
lemma mem_odd_inter_topPath_of_sameTwoDefectExterior
    {η : ZeroWindingEnvironment 64}
    (_hrel : SameZeroWindingExterior defectDomain twoDefectState η)
    (hp : topPathPresent η) :
    η ∈ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
      {ω | topPathPresent ω} := by
  refine ⟨?_, hp⟩
  change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 1
  rw [torusHasOrderedCrossings_iff η 0 0 1 1 (by norm_num [crossingN])]
  have hpref := highestStartPrefix_singleton_of_topPathPresent hp
  simpa [crossingN] using hasOrderedCrossings_of_highestStartPrefixFrom hpref

/-- The retained odd/path event has full conditional mass on the two-defect
exterior fibre. -/
lemma measureReal_odd_inter_topPath_twoDefect_eq_one :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
        {ω | topPathPresent ω}) = 1 := by
  have hm : (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
        {ω | topPathPresent ω}) = 1 := by
    apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
    intro η hη
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw
      64 defectDomain twoDefectState η hη
    have hp := topPathPresent_of_sameExterior hrel topPathPresent_twoDefectState
    exact mem_odd_inter_topPath_of_sameTwoDefectExterior hrel hp
  simp [Measure.real, hm]

/-- Legal insertion reverses the blocker on the retained fibre while
preserving both the fibre and its path observation. -/
lemma exposedStartEnvironmentFlip_blocker_iff_not
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η) :
    (exposedStartEnvironmentFlip η ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ↔
      η ∉ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0) := by
  have hp : topPathPresent η :=
    topPathPresent_of_sameExterior hrel topPathPresent_twoDefectState
  have hf := legalCenter_exposedStart_of_sameTwoDefectExterior hrel
  have hrelf := sameTwoDefectExterior_exposedStartEnvironmentFlip hrel
  have hpf := topPathPresent_exposedStartEnvironmentFlip_of_legal hf hp
  change adaptiveStartSideBlockData
      (normalizedHeight (periodicLift (exposedStartEnvironmentFlip η).1))
      0 (crossingN 8) 0 0 ↔
    ¬ adaptiveStartSideBlockData (normalizedHeight (periodicLift η.1))
      0 (crossingN 8) 0 0
  norm_num [crossingN]
  rw [adaptiveStartSideBlockData_zero_iff_exposedStart_positive hrelf hpf,
    adaptiveStartSideBlockData_zero_iff_exposedStart_positive hrel hp,
    evenSpin_exposedStartEnvironmentFlip η hf]
  rcases evenSpin_eq_or (normalizedHeight (periodicLift η.1)) exposedStart with hs | hs <;>
    simp [hs]

/-- Exact uniform blocker mass on the fixed two-defect exterior fibre. The
conditioning event is the actual revealed top path, not `Set.univ`. -/
theorem measureReal_blocker_inter_topPath_twoDefect_eq_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
        {ω | topPathPresent ω}) = (1 : ℝ) / 2 := by
  apply measureReal_uniformRelationFiberLaw_eq_half_of_involutive
    (sameZeroWindingExterior_refl defectDomain) exposedStartEnvironmentFlip
    exposedStartEnvironmentFlip_involutive twoDefectState
  · intro η hrel
    exact sameTwoDefectExterior_exposedStartEnvironmentFlip hrel
  · intro η hrel
    have hf := legalCenter_exposedStart_of_sameTwoDefectExterior hrel
    have hp : topPathPresent η :=
      topPathPresent_of_sameExterior hrel topPathPresent_twoDefectState
    have hpath := topPathPresent_exposedStartEnvironmentFlip_iff_of_legal hf
    have hblock := exposedStartEnvironmentFlip_blocker_iff_not hrel
    change (exposedStartEnvironmentFlip η ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∧
        topPathPresent (exposedStartEnvironmentFlip η)) ↔
      ¬ (η ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∧ topPathPresent η)
    have hpf' : topPathPresent (exposedStartEnvironmentFlip η) := hpath.mpr hp
    simp only [hp, hpf', and_true]
    exact hblock

/-- Positive-denominator conditional blocker probability on the fixed
two-defect fibre. -/
theorem blocker_inter_topPath_div_odd_inter_topPath_twoDefect_eq_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          {ω | topPathPresent ω}) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
          {ω | topPathPresent ω}) = (1 : ℝ) / 2 := by
  rw [measureReal_blocker_inter_topPath_twoDefect_eq_half,
    measureReal_odd_inter_topPath_twoDefect_eq_one, div_one]

/-- The same exact ratio on the stable adaptive observation fibre which
reveals only the top-path cell, not the subsequent start history. -/
theorem adaptive_blocker_inter_topPath_div_odd_inter_topPath_twoDefect_eq_half :
    (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          {ω | topPathPresent ω}) /
      (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
          {ω | topPathPresent ω}) = (1 : ℝ) / 2 := by
  rw [topPathAdaptiveLaw_twoDefect_eq_fixed]
  exact blocker_inter_topPath_div_odd_inter_topPath_twoDefect_eq_half

end
end SquareIce.TorusLimit.ExposedDefectUniformBlocker

open scoped Classical
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.measureReal_uniformRelationFiberLaw_eq_relationFiberExpectation
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.measureReal_uniformRelationFiberLaw_eq_half_of_involutive
