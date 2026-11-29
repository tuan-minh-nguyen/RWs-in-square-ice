import SquareIce.TorusLimit.AdaptiveProtectiveCriterion
import SquareIce.TorusLimit.ScarFreeHomogeneousPolar
import SquareIce.TorusLimit.ProjectedSignedLaw

/-!
# An exposed negative start defeats the all-positive-start blocker

The start-side blocker asks every start strictly below the last observed
positive crossing to carry spin plus. On a period-64 torus we realize the
flat-odd spin field except at start index `3`. The top positive path at index
`1` and that negative start are frozen outside a nonempty resampling domain.
Consequently the whole exterior fibre has no member of the first protective
event, although its odd event is charged. Hence no positive fibrewise constant
is available for this domain.

The argument does not use stability of the next even crossing, a frozen
crossing rectangle, finite-atom positivity, or an inverse-cardinality bound.
It is an obstruction to leaving a negative start exposed below the revealed
positive path, not a counterexample to a genuine explored family which puts
all such starts inside its resampling region. No partial-circuit estimate or
uniform decrement is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.ExposedStartFibreObstruction

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.AdaptiveProtectiveCriterion
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw

noncomputable section

/-- The exposed canonical start at index `3`, namely `(1,21)`. -/
def exposedStart : Lattice := rectangleStartVertex 0 1 0 3

lemma evenFace_exposedStart : EvenFace exposedStart := by
  norm_num [exposedStart, rectangleStartVertex, EvenFace, Int.even_iff]

lemma vertexMod_zero_ne_exposedStart :
    vertexMod 64 0 ≠ vertexMod 64 exposedStart := by
  norm_num [vertexMod, exposedStart, rectangleStartVertex]; decide

/-- All torus spins are positive except at the exposed start residue. -/
def exposedSpin : Vertex 64 → Bool :=
  fun v => decide (v ≠ vertexMod 64 exposedStart)

/-- Its canonical periodic one-Lipschitz height. -/
noncomputable def exposedHeight : Lattice → ℤ :=
  evenSpinHeight exposedSpin

lemma exposedHeight_add_horizontal (x : Lattice) :
    exposedHeight (x + (((64 : ℕ) : ℤ), 0)) = exposedHeight x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 64 (x + (((64 : ℕ) : ℤ), 0)) = vertexMod 64 x := by
    norm_num [vertexMod]; decide
  simp only [exposedHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₁ hn₀, hmod]

lemma exposedHeight_add_vertical (x : Lattice) :
    exposedHeight (x + (0, ((64 : ℕ) : ℤ))) = exposedHeight x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 64 (x + (0, ((64 : ℕ) : ℤ))) = vertexMod 64 x := by
    norm_num [vertexMod]; decide
  simp only [exposedHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₀ hn₁, hmod]

lemma exposedHeight_zero : exposedHeight 0 = 0 := by
  have hs : exposedSpin (vertexMod 64 0) = true := by
    simp [exposedSpin, vertexMod_zero_ne_exposedStart]
  simp [exposedHeight, evenSpinHeight, hs, EvenFace]

/-- The displayed height descends to the period-64 torus. -/
noncomputable def exposedTorusHeight : TorusHeight 64 where
  val := ⟨exposedHeight, exposedHeight_zero, evenSpinHeight_oneLipschitz exposedSpin⟩
  property x := ⟨exposedHeight_add_horizontal x, exposedHeight_add_vertical x⟩

/-- Away from the exposed residue the constructed height is exactly flat-odd. -/
lemma exposedHeight_eq_flatOdd_of_mod_ne {z : Lattice}
    (hz : vertexMod 64 z ≠ vertexMod 64 exposedStart) :
    exposedHeight z = flatOddHeight z := by
  by_cases he : EvenFace z
  · have hs : exposedSpin (vertexMod 64 z) = true := by simp [exposedSpin, hz]
    simp [exposedHeight, evenSpinHeight, flatOddHeight_apply, he, hs]
  · simp [exposedHeight, evenSpinHeight, flatOddHeight_apply, he]

/-- The exposed start has negative selected spin. -/
lemma evenSpin_exposedHeight_exposedStart : evenSpin exposedHeight exposedStart = -1 := by
  have hs : exposedSpin (vertexMod 64 exposedStart) = false := by simp [exposedSpin]
  norm_num [evenSpin, exposedHeight, evenSpinHeight, evenFace_exposedStart, hs, signPow]

/-- No height can have a signed crossing at index zero: its canonical start is
not an even face. -/
theorem not_hasCrossingAtStartIndex_zero (h : Lattice → ℤ) (sign : ℤ) :
    ¬ HasCrossingAtStartIndex h 0 1 0 sign 0 := by
  rintro ⟨z, hcross, hi⟩
  have hz : z = rectangleStartVertex 0 1 0 0 :=
    eq_rectangleStartVertex_of_crossesFrom hcross hi
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hcross
  have he : EvenFace z :=
    evenFace_mem_signedAgreementPath hp (List.mem_of_head? hhead)
  rw [hz] at he
  norm_num [rectangleStartVertex, EvenFace, Int.even_iff] at he

/-- The flat top path avoids the exposed residue. -/
lemma flatOddTopPath_exposedHeight (v : Lattice) (hv : v ∈ flatOddTopPath) :
    flatOddHeight v = exposedHeight v := by
  symm
  apply exposedHeight_eq_flatOdd_of_mod_ne
  norm_num [flatOddTopPath] at hv
  rcases hv with rfl | rfl <;>
    norm_num [vertexMod, exposedStart, rectangleStartVertex] <;> decide

/-- The same top path is a positive path for the exposed height. -/
lemma exposedTopPath_signed : SignedAgreementPath exposedHeight 1 flatOddTopPath := by
  exact highestStart_signedAgreementPath_congr
    flatOddTopPath_exposedHeight flatOddTopPath_signed

/-- The top path is an actual index-one positive crossing. -/
lemma exposedTopPath_hasPathCrossingAtStartIndex :
    HasPathCrossingAtStartIndex exposedHeight 0 1 0 1 1 flatOddTopPath := by
  refine ⟨(1, 23), ?_, by norm_num [crossingOrder]⟩
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ :=
    flatOddTopPath_crossesFromOnPath
  exact ⟨w, hhead, hlast, hstart, hend, hsupp, exposedTopPath_signed⟩

lemma exposedHeight_hasPositiveCrossingAtStartIndex_one :
    HasCrossingAtStartIndex exposedHeight 0 1 0 1 1 :=
  hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex
    exposedTopPath_hasPathCrossingAtStartIndex

/-- A negative selected spin occurs only at the exposed residue. -/
lemma vertexMod_eq_exposedStart_of_evenSpin_neg {z : Lattice}
    (hneg : evenSpin exposedHeight z = -1) :
    vertexMod 64 z = vertexMod 64 exposedStart := by
  by_contra hz
  have hplus : evenSpin exposedHeight z = 1 := by
    have he := flatOdd_evenSpin_apply z
    unfold evenSpin at he ⊢
    rw [exposedHeight_eq_flatOdd_of_mod_ne hz]
    exact he
  rw [hplus] at hneg
  norm_num at hneg

/-- Two distinct endpoints of a width-one crossing cannot both be at the
exposed residue. -/
lemma not_exposedHeight_hasNegativeCrossingAtStartIndex (j : ℕ) :
    ¬ HasCrossingAtStartIndex exposedHeight 0 1 0 (-1) j := by
  rintro ⟨z, hcross, hi⟩
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hcross
  have hzmem : z ∈ path := List.mem_of_head? hhead
  have hwmem : w ∈ path := List.mem_of_getLast? hlast
  have hzneg := (List.forall_iff_forall_mem.mp hp.1 z hzmem).2
  have hwneg := (List.forall_iff_forall_mem.mp hp.1 w hwmem).2
  have hzmod := vertexMod_eq_exposedStart_of_evenSpin_neg hzneg
  have hwmod := vertexMod_eq_exposedStart_of_evenSpin_neg hwneg
  have hmod : vertexMod 64 z = vertexMod 64 w := hzmod.trans hwmod.symm
  have hfst := congrArg Prod.fst hmod
  have hsnd := congrArg Prod.snd hmod
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z.1 w.1 64).mp hfst
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z.2 w.2 64).mp hsnd
  have hrz := (mem_crossingRectangle_iff 0).mp (hsupp z hzmem)
  have hrw := (mem_crossingRectangle_iff 0).mp (hsupp w hwmem)
  norm_num [crossingProgress, crossingStart, crossingOrder] at hrz hrw
  have hzw : z = w := by
    apply Prod.ext <;> omega
  subst w
  rw [hstart] at hend
  norm_num [crossingStart] at hend

/-- The canonical exposed height has the singleton history `[1]`. -/
lemma exposedHeight_highestStartPrefix_singleton :
    HighestStartPrefixFrom exposedHeight 0 1 0 1 0 [1] := by
  simp only [HighestStartPrefixFrom]
  refine ⟨by omega, by norm_num [orderedStartBound],
    exposedHeight_hasPositiveCrossingAtStartIndex_one, ?_, trivial⟩
  intro k hk0 hk1
  have hk : k = 0 := by omega
  subst k
  exact not_hasCrossingAtStartIndex_zero exposedHeight 1

lemma exposedHeight_noStartAfterPrefix_singleton :
    NoStartAfterPrefix exposedHeight 0 1 0 1 0 [1] := by
  simp only [NoStartAfterPrefix]
  intro j hj hjb
  exact not_exposedHeight_hasNegativeCrossingAtStartIndex j

/-- The unique exposed negative spin creates no crossing, so the complete
highest-start observation remains the flat one. -/
theorem exposedHeight_highestStartObservation :
    highestStartObservation exposedHeight 0 1 0 1 = [1] := by
  exact isHighestStartExploration_unique
    (highestStartObservation_spec exposedHeight 0 1 0 1).2
    ⟨exposedHeight_highestStartPrefix_singleton,
      exposedHeight_noStartAfterPrefix_singleton⟩

/-- A positive index-one crossing precludes the empty highest-start history. -/
lemma exposedHeight_hasOrderedCrossings_one :
    HasOrderedCrossings exposedHeight 0 1 0 1 1 :=
  hasOrderedCrossings_of_highestStartPrefixFrom
    exposedHeight_highestStartPrefix_singleton

/-- In particular the exposed centre itself is not in the next even event. -/
lemma not_exposedHeight_hasOrderedCrossings_two :
    ¬ HasOrderedCrossings exposedHeight 0 1 0 1 2 := by
  intro h
  have hl := (le_length_highestStartObservation_iff exposedHeight 0 1 0 1 2).mpr h
  rw [exposedHeight_highestStartObservation] at hl
  norm_num at hl

/-- If index one is eligible and index three is negative, the first
all-positive-start protective predicate is impossible. No assertion about
existence or stability of the next even crossing is used. -/
theorem not_adaptiveStartSideBlockData_zero_of_one_and_negative_three
    {h : Lattice → ℤ}
    (hone : HasCrossingAtStartIndex h 0 1 0 1 1)
    (hneg : evenSpin h (rectangleStartVertex 0 1 0 3) = -1) :
    ¬ adaptiveStartSideBlockData h 0 1 0 0 := by
  intro hdata
  let l := highestStartObservation h 0 1 0 1
  change 1 ≤ l.length ∧
    AllPositiveStartsFrom h 0 1 0 (l.getD (2 * 0) 0 + 1) at hdata
  have hlen : 1 ≤ l.length := hdata.1
  have hget : l.getD 0 0 = 1 := by
    cases hl : l with
    | nil => rw [hl] at hlen; simp at hlen
    | cons a tail =>
      have hp : HighestStartPrefixFrom h 0 1 0 1 0 l :=
        (highestStartObservation_spec h 0 1 0 1).2.1
      rw [hl] at hp
      simp only [HighestStartPrefixFrom] at hp
      have ha_le : a ≤ 1 := by
        by_contra ha
        exact hp.2.2.2.1 1 (by omega) (by omega) hone
      have ha_cross : HasCrossingAtStartIndex h 0 1 0 1 a := hp.2.2.1
      have ha_ne : a ≠ 0 := by
        intro ha
        subst a
        exact not_hasCrossingAtStartIndex_zero h 1 ha_cross
      have ha : a = 1 := by omega
      simp [ha]
  have hplus := hdata.2 3 (by rw [hget]; norm_num)
    (by norm_num [orderedStartBound])
  rw [hneg] at hplus
  norm_num at hplus

/-- An actual both-zero-winding representative of the exposed-start height. -/
noncomputable def exposedState : ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 exposedTorusHeight

local instance exposedNonempty : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨exposedState⟩

lemma normalizedHeight_exposedState :
    normalizedHeight (periodicLift exposedState.1) = exposedHeight := by
  have hlift : periodicLift exposedState.1 = torusHeightEnvironment exposedTorusHeight :=
    torusHeightEnvironment_eq_periodicLift 64 exposedTorusHeight
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  rfl

/-- Resample throughout the width-one rectangle except for the top path and
the exposed negative start. -/
def exposedDomain : Set Lattice :=
  {v | integerToPlane v ∈ crossingRectangle 0 1 0 ∧
    v ≠ exposedStart ∧ v ∉ flatOddTopPath}

lemma exposedDomain_nonempty : exposedDomain.Nonempty := by
  refine ⟨(2, 20), ?_⟩
  norm_num [exposedDomain, exposedStart, rectangleStartVertex, flatOddTopPath,
    mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma exposedStart_not_mem_exposedDomain : exposedStart ∉ exposedDomain := by
  intro h
  exact h.2.1 rfl

lemma flatOddTopPath_not_mem_exposedDomain {v : Lattice} (hv : v ∈ flatOddTopPath) :
    v ∉ exposedDomain := by
  intro h
  exact h.2.2 hv

lemma exposedState_mem_odd :
    exposedState ∈ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 := by
  change HasOrderedCrossingsOn (TorusSignedAgreementPath exposedState) 0
    (crossingN 8) 0 1 1
  rw [torusHasOrderedCrossings_iff exposedState 0 0 1 1 (by norm_num [crossingN]),
    normalizedHeight_exposedState]
  simpa [crossingN] using exposedHeight_hasOrderedCrossings_one

/-- The charged odd witness belongs to the residual, not to the next even
crossing event. -/
theorem exposedState_not_mem_next :
    exposedState ∉ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 := by
  intro h
  change HasOrderedCrossingsOn (TorusSignedAgreementPath exposedState) 0
    (crossingN 8) 0 1 2 at h
  rw [torusHasOrderedCrossings_iff exposedState 0 0 1 2 (by norm_num [crossingN]),
    normalizedHeight_exposedState] at h
  apply not_exposedHeight_hasOrderedCrossings_two
  simpa [crossingN] using h

/-- Every related configuration inherits the fixed negative start and the top
positive path, so none can belong to the first protective event. -/
theorem not_mem_exposedBlock_of_sameExterior {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior exposedDomain η exposedState) :
    η ∉ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 := by
  intro hη
  change adaptiveStartSideBlockData (normalizedHeight (periodicLift η.1))
    0 (crossingN 8) 0 0 at hη
  norm_num [crossingN] at hη
  have hone : HasCrossingAtStartIndex (normalizedHeight (periodicLift η.1)) 0 1 0 1 1 := by
    obtain ⟨z, hcross, hi⟩ := exposedTopPath_hasPathCrossingAtStartIndex
    refine ⟨z, ?_, hi⟩
    obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hcross
    refine ⟨flatOddTopPath, w, hhead, hlast, hstart, hend, hsupp, ?_⟩
    apply highestStart_signedAgreementPath_congr (h := exposedHeight) (path := flatOddTopPath)
      _ hsigned
    intro v hv
    have hh := hrel v (flatOddTopPath_not_mem_exposedDomain hv)
    change normalizedHeight (periodicLift exposedState.1) v =
      normalizedHeight (periodicLift η.1) v at hh
    rw [normalizedHeight_exposedState] at hh
    exact hh
  have hneg : evenSpin (normalizedHeight (periodicLift η.1)) exposedStart = -1 := by
    have hh := hrel exposedStart exposedStart_not_mem_exposedDomain
    change normalizedHeight (periodicLift exposedState.1) exposedStart =
      normalizedHeight (periodicLift η.1) exposedStart at hh
    rw [normalizedHeight_exposedState] at hh
    unfold evenSpin
    rw [← hh]
    exact evenSpin_exposedHeight_exposedStart
  apply not_adaptiveStartSideBlockData_zero_of_one_and_negative_three
    (h := normalizedHeight (periodicLift η.1)) hone
  · simpa only [exposedStart] using hneg
  · exact hη

/-- The actual charged exterior fibre has odd support but no protective
support. -/
theorem delta_nonpos_of_exposedDomain_startSideBlock (δ : ℝ)
    (hlocal : δ *
        (zeroWindingExteriorConditionalLaw 64 exposedDomain exposedState).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
      (zeroWindingExteriorConditionalLaw 64 exposedDomain exposedState).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ)) : δ ≤ 0 := by
  apply delta_nonpos_of_exterior_support_odd_and_no_block
    exposedDomain _ _ _ δ exposedState exposedState
    (sameZeroWindingExterior_refl exposedDomain exposedState)
    ⟨exposedState_mem_odd, Set.mem_univ _⟩ _ hlocal
  intro ζ hrel hζ
  exact not_mem_exposedBlock_of_sameExterior hrel hζ.1

/-- The same conclusion on an arbitrary actual adaptive exterior fibre,
without an observation-stability premise. The inclusion says that the
adaptive rule resamples only sites in the exhibited resampling region. -/
theorem delta_nonpos_of_adaptive_exposedDomain_startSideBlock
    {ι : Type*} (summary : ZeroWindingEnvironment 64 → ι)
    (domain : ι → Set Lattice) (δ : ℝ)
    (hsub : domain (summary exposedState) ⊆ exposedDomain)
    (hlocal : δ *
        (adaptiveZeroWindingExteriorConditionalLaw summary domain exposedState).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
      (adaptiveZeroWindingExteriorConditionalLaw summary domain exposedState).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ)) : δ ≤ 0 := by
  apply delta_nonpos_of_adaptive_support_odd_and_no_block
    summary domain _ _ _ δ exposedState exposedState
    (sameAdaptiveZeroWindingExterior_refl summary domain exposedState)
    ⟨exposedState_mem_odd, Set.mem_univ _⟩ _ hlocal
  intro ζ hrel hζ
  apply not_mem_exposedBlock_of_sameExterior (η := ζ) _ hζ.1
  intro v hv
  apply hrel.2 v
  intro hvD
  apply hv
  apply hsub
  rwa [hrel.1]

/-- Consequently this nonempty-domain formulation cannot supply the all-fibre
positive input to the existing decrement theorem. -/
theorem no_positive_exposedDomain_startSideBlock_fiberwise :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ZeroWindingEnvironment 64,
      δ * (zeroWindingExteriorConditionalLaw 64 exposedDomain ω).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
        (zeroWindingExteriorConditionalLaw 64 exposedDomain ω).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ) := by
  rintro ⟨δ, hδ, hlocal⟩
  exact (not_lt_of_ge (delta_nonpos_of_exposedDomain_startSideBlock δ (hlocal exposedState))) hδ

/-- Adaptive-fibre form of the nonexistence statement. -/
theorem no_positive_adaptive_exposedDomain_startSideBlock_fiberwise
    {ι : Type*} (summary : ZeroWindingEnvironment 64 → ι)
    (domain : ι → Set Lattice)
    (hsub : domain (summary exposedState) ⊆ exposedDomain) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ZeroWindingEnvironment 64,
      δ * (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩ Set.univ) ≤
        (adaptiveZeroWindingExteriorConditionalLaw summary domain ω).toMeasure.real
          (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ Set.univ) := by
  rintro ⟨δ, hδ, hlocal⟩
  have hnonpos := delta_nonpos_of_adaptive_exposedDomain_startSideBlock
    summary domain δ hsub (hlocal exposedState)
  exact (not_lt_of_ge hnonpos) hδ

end

end SquareIce.TorusLimit.ExposedStartFibreObstruction
