import SquareIce.Components.ConditionalOrderedNextPairRefinement
import SquareIce.TorusLimit.ExposedDomainStabilityObstruction
import SquareIce.TorusLimit.FiniteComponentFlipDLR

set_option autoImplicit false
set_option warningAsError true

/-!
# Non-vacuity checks for canonical truncated path cells

Two unselected geometric paths give overlapping observations on flat odd
height, so canonical selection is doing real work.  Moreover, the flat and
two-defect heights share the same truncated start-and-path observation but
disagree about the next even crossing: the refinement has not revealed the
complete maximal exploration.  A selected cell and its start-prefix
denominator are positively charged on the actual period-two zero-winding law.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.Client

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.FiniteComponentFlipDLR

noncomputable section

/-- Before selection, two different paths are both genuine data for the same
flat truncated prefix.  Hence arbitrary path cells cannot be summed as though
they were disjoint. -/
theorem flatOdd_two_unselected_prefixPathData :
    ∃ p q : Fin ([1] : List ℕ).length → List Lattice, p ≠ q ∧
      HighestStartPrefixPathData flatOddHeight 0 1 0 1 [1] p ∧
      HighestStartPrefixPathData flatOddHeight 0 1 0 1 [1] q := by
  refine ⟨fun _ => flatOddTopPath, fun _ => flatOddTopLowPath, ?_, ?_, ?_⟩
  · intro heq
    have hpaths := congrFun heq ⟨0, by simp⟩
    change flatOddTopPath = flatOddTopLowPath at hpaths
    norm_num [flatOddTopPath, flatOddTopLowPath] at hpaths
  · refine ⟨flatOdd_highestStartPrefix_singleton, fun i => ?_⟩
    fin_cases i
    simpa using flatOddTopPath_hasPathCrossingAtStartIndex
  · refine ⟨flatOdd_highestStartPrefix_singleton, fun i => ?_⟩
    fin_cases i
    simpa using flatOddTopLowPath_hasPathCrossingAtStartIndex

/-- At the flat singleton prefix, the new selector picks the accepted upper
geometric path rather than either an arbitrary path or the lower alternative. -/
theorem flatOdd_canonicalPrefixPaths_eq_top (i : Fin ([1] : List ℕ).length) :
    canonicalPrefixPaths flatOddHeight 0 1 0 1
      flatOdd_highestStartPrefix_singleton i = flatOddTopPath := by
  fin_cases i
  simpa [canonicalPrefixPaths] using flatOddTopPath_eq_canonical.symm

/-- The two-defect height has the same singleton highest-start prefix as the
flat height.  Its new negative crossing occurs only after that prefix. -/
theorem twoDefectHeight_highestStartPrefix_singleton :
    HighestStartPrefixFrom twoDefectHeight 0 1 0 1 0 [1] := by
  simp only [HighestStartPrefixFrom]
  refine ⟨by omega, by norm_num [orderedStartBound],
    twoDefectHeight_hasPositiveCrossingAtStartIndex_one, ?_, trivial⟩
  intro k hk0 hk1
  have hk : k = 0 := by omega
  subst k
  exact not_hasCrossingAtStartIndex_zero twoDefectHeight 1

/-- Fixed truncated start-and-path data do not determine the next crossing.
The two genuine heights below share both pieces of revealed data, while the
next even event is false on the first and true on the second. -/
theorem fixed_start_and_path_do_not_determine_next :
    let p : Fin ([1] : List ℕ).length → List Lattice := fun _ => flatOddTopPath
    HighestStartPrefixPathData flatOddHeight 0 1 0 1 [1] p ∧
      HighestStartPrefixPathData twoDefectHeight 0 1 0 1 [1] p ∧
      ¬ HasOrderedCrossings flatOddHeight 0 1 0 1 2 ∧
      HasOrderedCrossings twoDefectHeight 0 1 0 1 2 := by
  let p : Fin ([1] : List ℕ).length → List Lattice := fun _ => flatOddTopPath
  have hflat : HighestStartPrefixPathData flatOddHeight 0 1 0 1 [1] p := by
    refine ⟨flatOdd_highestStartPrefix_singleton, fun i => ?_⟩
    fin_cases i
    simpa [p] using flatOddTopPath_hasPathCrossingAtStartIndex
  have hdefect : HighestStartPrefixPathData twoDefectHeight 0 1 0 1 [1] p := by
    refine ⟨twoDefectHeight_highestStartPrefix_singleton, fun i => ?_⟩
    fin_cases i
    simpa [p] using twoDefectTopPath_hasPathCrossingAtStartIndex
  have hnflat : ¬ HasOrderedCrossings flatOddHeight 0 1 0 1 2 := by
    intro h
    have hl := (le_length_highestStartObservation_iff flatOddHeight 0 1 0 1 2).mpr h
    rw [flatOdd_highestStartObservation] at hl
    norm_num at hl
  exact ⟨hflat, hdefect, hnflat, twoDefectHeight_hasOrderedCrossings_two⟩

/-- One known atom gives positive real mass after a measurable pushforward of
a finite uniform law.  This is only the normalization calculation used by the
finite-volume clients below. -/
theorem measureReal_map_uniform_pos_of_mem
    {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    {A : Set β} (hA : MeasurableSet A) {a : α} (ha : f a ∈ A) :
    0 < (Measure.map f (PMF.uniformOfFintype α).toMeasure).real A := by
  rw [map_measureReal_apply hf hA]
  let _ : Fintype (f ⁻¹' A) := Fintype.ofFinite _
  rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _ (hA.preimage hf)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have ha' : a ∈ f ⁻¹' A := ha
  have hnum : 0 < Fintype.card (f ⁻¹' A) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha'⟩⟩
  have hden : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

/-- Positivity on the genuine period-two zero-winding lift of any measurable
cell containing the flat sample. -/
theorem zeroWindingProbability_zero_pos_of_flatOddSample_mem
    {A : Set Environment} (hA : MeasurableSet A)
    (hmem : periodicLift (flatOddSample 1).1 ∈ A) :
    0 < (zeroWindingProbability 0 : Measure Environment).real A := by
  change 0 < (zeroWindingFiniteVolumeMeasure 2).real A
  unfold zeroWindingFiniteVolumeMeasure zeroWindingMeasure
  exact measureReal_map_uniform_pos_of_mem (measurable_zeroWindingLift 2) hA hmem

/-- The fixed flat start-prefix event has a positive, exactly normalized
finite-volume denominator. -/
theorem zeroWindingProbability_zero_flatStartPrefix_mass_pos :
    0 < (zeroWindingProbability 0 : Measure Environment).real
      (highestStartPrefixEvent 0 1 0 1 [1]) := by
  apply zeroWindingProbability_zero_pos_of_flatOddSample_mem
    (isClopen_highestStartPrefixEvent 0 1 0 1 [1]).2.measurableSet
  change HighestStartPrefixFrom
    (normalizedHeight (periodicLift (flatOddSample 1).1)) 0 1 0 1 0 [1]
  rw [normalizedHeight_flatOddSample]
  exact flatOdd_highestStartPrefix_singleton

/-- At least one canonical finite path cell is positively charged on the
actual period-two zero-winding law.  This is a selected cell, not merely one
of the two overlapping unselected observations. -/
theorem exists_zeroWindingProbability_zero_boxedCanonical_mass_pos :
    ∃ p : BoxedPrefixPathFamily 0 1 [1],
      0 < (zeroWindingProbability 0 : Measure Environment).real
        (boxedCanonicalPrefixPathEvent 0 1 0 1 [1] p) := by
  obtain ⟨p, hp⟩ := exists_boxedCanonicalPrefixPathFamily
    (h := flatOddHeight) (x := 0) (n := 1) (d := 0) (sign := 1)
    flatOdd_highestStartPrefix_singleton
  refine ⟨p, ?_⟩
  apply zeroWindingProbability_zero_pos_of_flatOddSample_mem
    (isClopen_canonicalPrefixPathEvent 0 1 0 1 [1] (unboxPrefixPaths p)).2.measurableSet
  change IsCanonicalPrefixPathFamily
    (normalizedHeight (periodicLift (flatOddSample 1).1)) 0 1 0 1 [1]
    (unboxPrefixPaths p)
  rw [normalizedHeight_flatOddSample]
  exact hp

/-- The summed conditional ratio bound has a genuine positive-denominator
instance on the period-two zero-winding law.  It remains only an upper bound;
no uniform positive blocker mass or exponential recursion is claimed. -/
theorem zeroWindingProbability_zero_summed_ratio_le_one :
    (∑ p : BoxedPrefixPathFamily 0 1 [1],
      (zeroWindingProbability 0 : Measure Environment).real
        ({ω | HasOrderedCrossings (normalizedHeight ω) 0 1 0 1 (2 * (0 + 1))} ∩
          (boxedCanonicalPrefixPathEvent 0 1 0 1 [1] p ∩ Set.univ))) /
        (zeroWindingProbability 0 : Measure Environment).real
          (highestStartPrefixEvent 0 1 0 1 [1] ∩ Set.univ) +
      (∑ p : BoxedPrefixPathFamily 0 1 [1],
        (zeroWindingProbability 0 : Measure Environment).real
          (highestStartPrefixBlock 0 1 0 [1] ∩
            (boxedCanonicalPrefixPathEvent 0 1 0 1 [1] p ∩ Set.univ))) /
        (zeroWindingProbability 0 : Measure Environment).real
          (highestStartPrefixEvent 0 1 0 1 [1] ∩ Set.univ) ≤ 1 := by
  apply sum_measureReal_nextEven_ratio_add_prefixBlock_ratio_le_one
    (x := 0) (n := 1) (d := 0) (l := [1]) 0 (by norm_num) Set.univ MeasurableSet.univ
  simpa only [Set.inter_univ] using zeroWindingProbability_zero_flatStartPrefix_mass_pos

end
end SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.Client
