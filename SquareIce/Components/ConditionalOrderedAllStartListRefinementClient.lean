import SquareIce.Components.ConditionalOrderedAllStartListRefinement
import SquareIce.Components.ConditionalOrderedNextPairRefinementClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Actual-model non-vacuity for all-start-list summation

The flat odd height supplies the nonempty highest-start list `[1]`.  It belongs
to the finite all-list catalogue at `j = 0`, and its prefix cell has positive
mass for the genuine period-two zero-winding law.  Consequently the summed
conditional ratio has a strictly positive denominator on an actual model.
This is not an empty-prefix or zero-mass instance, and it asserts no positive
blocker ratio or recursive decrement.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.AllStartLists.Client

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.FiniteComponentFlipDLR
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.AllStartLists
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.Client

noncomputable section

/-- The actual nonempty flat odd prefix, packaged in the finite all-start-list
catalogue at odd length one. -/
def flatOddBoundedStartPrefix : BoundedOddStartPrefix 1 0 :=
  boundedOddStartPrefixOfHighest (h := flatOddHeight) (x := 0) (n := 1)
    (d := 0) (sign := 1) 0 (by norm_num) flatOdd_highestStartPrefix_singleton

@[simp] theorem flatOddBoundedStartPrefix_val :
    flatOddBoundedStartPrefix.1 = [1] := rfl

/-- Its tuple code contains start index one, rather than a defaulted zero or
an empty-list entry. -/
theorem flatOddBoundedStartPrefix_code_apply (i : Fin (2 * 0 + 1)) :
    boundedOddStartPrefixCode flatOddBoundedStartPrefix i = ⟨1, by norm_num [orderedStartBound]⟩ := by
  apply Fin.ext
  fin_cases i
  rfl

/-- The all-list odd-stage denominator is positively charged on the genuine
period-two zero-winding law. -/
theorem zeroWindingProbability_zero_oddOrderedCrossing_mass_pos :
    0 < (zeroWindingProbability 0 : Measure Environment).real
      (oddOrderedCrossingEvent 0 1 0 1 0) := by
  have hpos := zeroWindingProbability_zero_flatStartPrefix_mass_pos
  apply lt_of_lt_of_le hpos
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change HasOrderedCrossings (normalizedHeight ω) 0 1 0 1 (2 * 0 + 1)
  have hm := hasOrderedCrossings_of_highestStartPrefixFrom hω
  simpa only [Nat.mul_zero, Nat.zero_add, List.length_singleton] using hm

/-- The same positive denominator in the literal `E = Set.univ` position used
by the conditional all-list estimate. -/
theorem zeroWindingProbability_zero_oddOrderedCrossing_inter_univ_mass_pos :
    0 < (zeroWindingProbability 0 : Measure Environment).real
      (oddOrderedCrossingEvent 0 1 0 1 0 ∩ Set.univ) := by
  simpa only [Set.inter_univ] using zeroWindingProbability_zero_oddOrderedCrossing_mass_pos

/-- At least one cell in the new two-level all-list/path catalogue has
positive mass on the actual period-two zero-winding law. -/
theorem exists_zeroWindingProbability_zero_allStartList_boxedCanonical_mass_pos :
    ∃ l : BoundedOddStartPrefix 1 0, ∃ p : BoxedPrefixPathFamily 0 1 l.1,
      0 < (zeroWindingProbability 0 : Measure Environment).real
        (boxedCanonicalPrefixPathEvent 0 1 0 1 l.1 p) := by
  refine ⟨flatOddBoundedStartPrefix, ?_⟩
  simpa only [flatOddBoundedStartPrefix_val] using
    exists_zeroWindingProbability_zero_boxedCanonical_mass_pos

/-- Positive-denominator all-list estimate on the actual period-two
zero-winding law.  The sum ranges over every bounded singleton start list,
and then over every canonical path catalogue for each such list. -/
theorem zeroWindingProbability_zero_allStartList_summed_ratio_le_one :
    (∑ l : BoundedOddStartPrefix 1 0, ∑ p : BoxedPrefixPathFamily 0 1 l.1,
      (zeroWindingProbability 0 : Measure Environment).real
        ({ω | HasOrderedCrossings (normalizedHeight ω) 0 1 0 1 (2 * (0 + 1))} ∩
          (boxedCanonicalPrefixPathEvent 0 1 0 1 l.1 p ∩ Set.univ))) /
      (zeroWindingProbability 0 : Measure Environment).real
        (oddOrderedCrossingEvent 0 1 0 1 0 ∩ Set.univ) +
    (∑ l : BoundedOddStartPrefix 1 0, ∑ p : BoxedPrefixPathFamily 0 1 l.1,
      (zeroWindingProbability 0 : Measure Environment).real
        (highestStartPrefixBlock 0 1 0 l.1 ∩
          (boxedCanonicalPrefixPathEvent 0 1 0 1 l.1 p ∩ Set.univ))) /
      (zeroWindingProbability 0 : Measure Environment).real
        (oddOrderedCrossingEvent 0 1 0 1 0 ∩ Set.univ) ≤ 1 := by
  exact sum_measureReal_allStartList_nextEven_ratio_add_prefixBlock_ratio_le_one
    0 1 0 0 Set.univ MeasurableSet.univ (zeroWindingProbability 0 : Measure Environment)
    zeroWindingProbability_zero_oddOrderedCrossing_inter_univ_mass_pos

end
end SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.AllStartLists.Client
