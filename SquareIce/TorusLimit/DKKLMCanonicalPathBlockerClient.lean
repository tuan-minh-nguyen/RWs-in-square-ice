import SquareIce.TorusLimit.DKKLMCanonicalPathBlocker

set_option autoImplicit false
set_option warningAsError true

/-!
# Non-vacuous clients for the canonical path-cell blocker

The second defect gives a non-full flip-invariant restriction of the retained
canonical cell. Both that restriction and its complement are charged by the
actual conditional fibre, the next-even numerator is nonempty, and the blocker
numerator is nonempty as well.

We then push the stable adaptive period-64 path-fibre law forward by the
original `periodicLift`. The resulting full-plane `Environment` statement uses
the finite boxed canonical-path catalogue and the literal adaptive blocker and
ordered-crossing events, with no torus-only event aliases in its conclusion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.TorusLimit.DKKLMCanonicalPathBlocker.Client

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedDefectUniformBlocker
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement
open SquareIce.TorusLimit.DKKLMCanonicalPathBlocker

noncomputable section

local instance twoDefectNonemptyClient : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨twoDefectState⟩

/-- A related atom gives positive real mass to every event containing it. -/
theorem measureReal_twoDefectFiber_pos_of_related_mem
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain η twoDefectState)
    {A : Set (ZeroWindingEnvironment 64)} (hmem : η ∈ A) :
    0 < (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real A := by
  have hatom : 0 <
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real {η} := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton η)]
    apply ENNReal.toReal_pos
    · have hp : 0 < zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState η := by
        rw [zeroWindingExteriorConditionalLaw_apply, if_pos hrel]
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      exact hp.ne'
    · exact PMF.apply_ne_top _ _
  exact hatom.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))

/-- The second defect remains negative. Unlike `Set.univ`, this event splits
the retained two-defect fibre nontrivially. -/
def negativeEndNegativeEvent : Set (ZeroWindingEnvironment 64) :=
  {ω | evenSpin (normalizedHeight (periodicLift ω.1)) negativeEnd = -1}

/-- The exposed-start flip does not change the second defect, so the new
restriction is invariant on the retained fibre. -/
theorem exposedStartEnvironmentFlip_negativeEndNegativeEvent_iff
    {η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain twoDefectState η) :
    exposedStartEnvironmentFlip η ∈ negativeEndNegativeEvent ↔
      η ∈ negativeEndNegativeEvent := by
  have hf := legalCenter_exposedStart_of_sameTwoDefectExterior hrel
  have hh := exposedStartEnvironmentFlip_apply_of_not_mem η hf
    (x := negativeEnd) vertexMod_exposedStart_ne_negativeEnd.symm
  change evenSpin (normalizedHeight (periodicLift (exposedStartEnvironmentFlip η).1))
      negativeEnd = -1 ↔
    evenSpin (normalizedHeight (periodicLift η.1)) negativeEnd = -1
  unfold evenSpin
  rw [hh]

/-- The original two-defect state belongs to the restricted canonical cell. -/
theorem twoDefectState_mem_widthOneCanonicalPathCell_negative :
    twoDefectState ∈ widthOneCanonicalPathCell ∩ negativeEndNegativeEvent := by
  constructor
  · rw [widthOneCanonicalPathCell_eq_topPath]
    exact topPathPresent_twoDefectState
  · change evenSpin (normalizedHeight (periodicLift twoDefectState.1)) negativeEnd = -1
    rw [normalizedHeight_twoDefectState]
    exact evenSpin_twoDefectHeight_negativeEnd

/-- The related flat state is in the canonical cell but not in its
negative-second-defect restriction. -/
theorem flatBlockState_not_mem_widthOneCanonicalPathCell_negative :
    flatBlockState ∉ widthOneCanonicalPathCell ∩ negativeEndNegativeEvent := by
  intro hmem
  have hs := hmem.2
  change evenSpin (normalizedHeight (periodicLift flatBlockState.1)) negativeEnd = -1 at hs
  rw [ExposedDomainStabilityObstruction.normalizedHeight_flatBlockState,
    flatOdd_evenSpin_apply] at hs
  norm_num at hs

/-- The restricted cell has positive denominator and positive complement.
The ratio is not a vacuous or full-fibre restatement. -/
theorem negativeEndNegative_canonicalCell_and_complement_pos :
    0 < (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent) ∧
      0 < (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent)ᶜ := by
  constructor
  · exact measureReal_twoDefectFiber_pos_of_related_mem
      (sameZeroWindingExterior_refl defectDomain twoDefectState)
      twoDefectState_mem_widthOneCanonicalPathCell_negative
  · exact measureReal_twoDefectFiber_pos_of_related_mem
      sameExterior_flatBlockState_twoDefect
      flatBlockState_not_mem_widthOneCanonicalPathCell_negative

/-- Exact blocker ratio on the non-full negative-second-defect restriction. -/
theorem blocker_inter_canonicalCell_negative_div_eq_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent)) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent) = (1 : ℝ) / 2 := by
  exact blocker_inter_widthOneCanonicalPathCell_inter_div_eq_half
    negativeEndNegativeEvent
    (fun hrel => exposedStartEnvironmentFlip_negativeEndNegativeEvent_iff hrel)
    negativeEndNegative_canonicalCell_and_complement_pos.1

/-- Next-even ratio on the same non-full restriction and denominator. -/
theorem next_inter_canonicalCell_negative_div_le_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
          (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent)) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent) ≤ (1 : ℝ) / 2 := by
  exact next_inter_widthOneCanonicalPathCell_inter_div_le_half
    negativeEndNegativeEvent
    (fun hrel => exposedStartEnvironmentFlip_negativeEndNegativeEvent_iff hrel)
    negativeEndNegative_canonicalCell_and_complement_pos.1

/-- The next-even numerator on that restricted cell is genuinely nonempty. -/
theorem next_canonicalCell_negative_mass_pos :
    0 < (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent)) := by
  apply measureReal_twoDefectFiber_pos_of_related_mem
    (sameZeroWindingExterior_refl defectDomain twoDefectState)
  exact ⟨twoDefectState_mem_next, twoDefectState_mem_widthOneCanonicalPathCell_negative⟩

/-- The flipped two-defect atom is a charged blocker member of the same
restricted canonical cell. -/
theorem flippedTwoDefectState_mem_blocker_canonicalCell_negative :
    exposedStartEnvironmentFlip twoDefectState ∈
      zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent) := by
  have hrel : SameZeroWindingExterior defectDomain twoDefectState twoDefectState :=
    sameZeroWindingExterior_refl defectDomain twoDefectState
  have hbase := twoDefectState_mem_widthOneCanonicalPathCell_negative
  have hnot : twoDefectState ∉ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 := by
    intro hb
    have hb' : adaptiveStartSideBlockData
        (normalizedHeight (periodicLift twoDefectState.1)) 0 (crossingN 8) 0 0 := hb
    norm_num [crossingN] at hb'
    have hs := (adaptiveStartSideBlockData_zero_iff_exposedStart_positive
      hrel topPathPresent_twoDefectState).mp hb'
    rw [normalizedHeight_twoDefectState, evenSpin_twoDefectHeight_exposedStart] at hs
    norm_num at hs
  refine ⟨(exposedStartEnvironmentFlip_blocker_iff_not hrel).mpr hnot, ?_, ?_⟩
  · exact (exposedStartEnvironmentFlip_mem_widthOneCanonicalPathCell_iff hrel).mpr hbase.1
  · exact (exposedStartEnvironmentFlip_negativeEndNegativeEvent_iff hrel).mpr hbase.2

/-- The blocker numerator is also nonempty on the non-full restriction. -/
theorem blocker_canonicalCell_negative_mass_pos :
    0 < (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
        (widthOneCanonicalPathCell ∩ negativeEndNegativeEvent)) := by
  apply measureReal_twoDefectFiber_pos_of_related_mem
    (η := exposedStartEnvironmentFlip twoDefectState)
    (sameZeroWindingExterior_symm
      (sameTwoDefectExterior_exposedStartEnvironmentFlip
        (sameZeroWindingExterior_refl defectDomain twoDefectState)))
  exact flippedTwoDefectState_mem_blocker_canonicalCell_negative

/-- The stable adaptive path-cell law pushed forward to actual full-plane
square-ice environments by its original periodic lift. -/
def adaptiveWidthOneEnvironmentLaw : Measure Environment :=
  Measure.map (fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1)
    (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
      twoDefectState).toMeasure

/-- The actual finite boxed canonical-path cell on `Environment`. -/
def widthOneEnvironmentPathCell : Set Environment :=
  boxedCanonicalPrefixPathEvent 0 1 0 1 [1] widthOneTopBoxedPathFamily

/-- Measurability of the periodic lift used for the full-plane client. -/
theorem measurable_zeroWindingPeriodicLift64 :
    Measurable (fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1) :=
  (measurable_periodicLift 64).comp Measurable.of_discrete

/-- The boxed path cell is clopen, hence measurable. -/
theorem measurableSet_widthOneEnvironmentPathCell :
    MeasurableSet widthOneEnvironmentPathCell := by
  exact (isClopen_canonicalPrefixPathEvent 0 1 0 1 [1]
    (unboxPrefixPaths widthOneTopBoxedPathFamily)).2.measurableSet

/-- Measure evaluation on the pushed-forward adaptive law reduces to the fixed
two-defect exterior fibre by the checked equality of those two PMFs. -/
theorem measureReal_adaptiveWidthOneEnvironmentLaw
    (A : Set Environment) (hA : MeasurableSet A) :
    adaptiveWidthOneEnvironmentLaw.real A =
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        ((fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1) ⁻¹' A) := by
  unfold adaptiveWidthOneEnvironmentLaw
  rw [topPathAdaptiveLaw_twoDefect_eq_fixed]
  change ((Measure.map (fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1)
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure) A).toReal =
    ((zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure
      ((fun ω : ZeroWindingEnvironment 64 => periodicLift ω.1) ⁻¹' A)).toReal
  rw [Measure.map_apply measurable_zeroWindingPeriodicLift64 hA]

/-- Full-plane measure of the finite boxed path cell is exactly one under the
adaptively conditioned lift. -/
theorem adaptiveWidthOneEnvironmentLaw_pathCell_eq_one :
    adaptiveWidthOneEnvironmentLaw.real widthOneEnvironmentPathCell = 1 := by
  rw [measureReal_adaptiveWidthOneEnvironmentLaw _ measurableSet_widthOneEnvironmentPathCell]
  change (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
    widthOneBoxedCanonicalPathCell = 1
  rw [widthOneBoxedCanonicalPathCell_eq]
  exact measureReal_widthOneCanonicalPathCell_twoDefect_eq_one

/-- Full-plane exact blocker mass on the literal adaptive-start blocker and
finite boxed canonical path cell. -/
theorem adaptiveWidthOneEnvironmentLaw_blocker_inter_pathCell_eq_half :
    adaptiveWidthOneEnvironmentLaw.real
      (adaptiveStartSideBlock 0 (crossingN 8) 0 0 ∩ widthOneEnvironmentPathCell) =
        (1 : ℝ) / 2 := by
  rw [measureReal_adaptiveWidthOneEnvironmentLaw _
    ((measurableSet_adaptiveStartSideBlock 0 (crossingN 8) 0 0).inter
      measurableSet_widthOneEnvironmentPathCell)]
  rw [Set.preimage_inter]
  change (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
    (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩ widthOneBoxedCanonicalPathCell) = (1 : ℝ) / 2
  rw [widthOneBoxedCanonicalPathCell_eq]
  have hE : ∀ {η : ZeroWindingEnvironment 64},
      SameZeroWindingExterior defectDomain twoDefectState η →
        (exposedStartEnvironmentFlip η ∈ (Set.univ : Set (ZeroWindingEnvironment 64)) ↔
          η ∈ Set.univ) := by
    intro η _hrel
    simp
  have hm := measureReal_blocker_inter_widthOneCanonicalPathCell_inter Set.univ hE
  simpa only [Set.inter_univ, measureReal_widthOneCanonicalPathCell_twoDefect_eq_one,
    mul_one] using hm

/-- Full-plane next-even ratio with the finite boxed path-cell denominator.
This uses the literal `orderedCrossingEvent`, not its torus abbreviation. -/
theorem adaptiveWidthOneEnvironmentLaw_next_div_pathCell_le_half :
    adaptiveWidthOneEnvironmentLaw.real
        (orderedCrossingEvent 0 8 0 1 2 ∩ widthOneEnvironmentPathCell) /
      adaptiveWidthOneEnvironmentLaw.real widthOneEnvironmentPathCell ≤ (1 : ℝ) / 2 := by
  rw [measureReal_adaptiveWidthOneEnvironmentLaw _
    ((isClopen_orderedCrossingEvent 0 8 0 1 2).2.measurableSet.inter
      measurableSet_widthOneEnvironmentPathCell),
    measureReal_adaptiveWidthOneEnvironmentLaw _ measurableSet_widthOneEnvironmentPathCell]
  rw [Set.preimage_inter]
  rw [← torusOrderedCrossingEvent_eq_preimage 0 8 0 1 2 (by norm_num [crossingN])]
  change (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩ widthOneBoxedCanonicalPathCell) /
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      widthOneBoxedCanonicalPathCell ≤ (1 : ℝ) / 2
  rw [widthOneBoxedCanonicalPathCell_eq]
  have hE : ∀ {η : ZeroWindingEnvironment 64},
      SameZeroWindingExterior defectDomain twoDefectState η →
        (exposedStartEnvironmentFlip η ∈ (Set.univ : Set (ZeroWindingEnvironment 64)) ↔
          η ∈ Set.univ) := by
    intro η _hrel
    simp
  have hden : 0 <
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (widthOneCanonicalPathCell ∩ Set.univ) := by
    rw [Set.inter_univ, measureReal_widthOneCanonicalPathCell_twoDefect_eq_one]
    norm_num
  simpa only [Set.inter_univ] using
    next_inter_widthOneCanonicalPathCell_inter_div_le_half Set.univ hE hden

end
end SquareIce.TorusLimit.DKKLMCanonicalPathBlocker.Client
