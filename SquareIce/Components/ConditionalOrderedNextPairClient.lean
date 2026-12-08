import SquareIce.Components.ConditionalOrderedNextPair
import SquareIce.Components.ActualCircuitRectangleAlternatingClient
import SquareIce.TorusLimit.ChargedFrozenFibre

set_option autoImplicit false
set_option warningAsError true

/-!
# Non-vacuous clients for the truncated successive-pair exploration

The charged height realizes a length-one highest-start prefix followed by an
actual negative extension.  The flat-odd height realizes the positive-start
block instead.  On the actual normalized period-64 both-zero-winding law, both
the second-crossing event and the disjoint blocker have positive mass.  Their
sum is bounded by the first odd-crossing mass.  This is an unconditional finite
mass inequality, not a fibre-uniform conditional decrement or a recursion.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair.Client

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement
open SquareIce.TorusLimit.ChargedFrozenFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

noncomputable section

/-- A genuine one-entry positive prefix on the accepted charged height has an
equally genuine negative extension.  The prefix has one entry, not zero. -/
theorem chargedHeight_first_prefix_negative_extension :
    ∃ l : List ℕ, ∃ k : ℕ, l.length = 1 ∧
      HighestStartPrefixFrom periodicHeight 0 1 0 1 0 l ∧
      HighestStartPrefixFrom periodicHeight 0 1 0 1 0 (l ++ [k]) ∧
      HasCrossingAtStartIndex periodicHeight 0 1 0 (-1) k := by
  have hone : HasOrderedCrossings periodicHeight 0 1 0 1 1 :=
    chargedHeight_hasOrderedCrossings_two.prefix (by omega)
  obtain ⟨l, hl, hp⟩ :=
    (hasOrderedCrossings_iff_exists_highestStartPrefix periodicHeight 0 1 0 1 1).mp hone
  have hnext : HasOrderedCrossings periodicHeight 0 1 0 1 (l.length + 1) := by
    rw [hl]
    norm_num
    exact chargedHeight_hasOrderedCrossings_two
  obtain ⟨k, hk⟩ := (hasOrderedCrossings_succ_iff_exists_append_single hp).mp hnext
  refine ⟨l, k, hl, hp, hk, ?_⟩
  exact hasCrossingAtStartIndex_neg_one_of_odd_append_single (j := 0) (by omega) hk

/-- The same one-step mechanism is non-vacuously blocked on flat-odd height:
all remaining start vertices carry positive spin. -/
theorem flatOdd_first_prefix_no_negative_extension :
    ∃ l : List ℕ, l.length = 1 ∧
      HighestStartPrefixFrom flatOddHeight 0 1 0 1 0 l ∧
      ¬ HasOrderedCrossings flatOddHeight 0 1 0 1 2 := by
  obtain ⟨l, hl, hp⟩ :=
    (hasOrderedCrossings_iff_exists_highestStartPrefix flatOddHeight 0 1 0 1 1).mp
      flatOdd_hasOrderedCrossings_one
  refine ⟨l, hl, hp, ?_⟩
  have htwo : 2 = 2 * (0 + 1) := by norm_num
  rw [htwo]
  apply not_hasOrderedCrossings_next_even_of_allPositiveStartsFrom 0 (by omega) hp
  intro k hlo hbound
  exact flatOdd_evenSpin_apply _

/-- The preceding odd stage on the actual period-64 torus model. -/
def actualFirstOddEvent : Set (ZeroWindingEnvironment 64) :=
  torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1

/-- The next even stage: an actual second alternating crossing. -/
def actualSecondEvenEvent : Set (ZeroWindingEnvironment 64) :=
  torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2

/-- The protective positive-start event after the first positive crossing. -/
def actualFirstPrefixBlock : Set (ZeroWindingEnvironment 64) :=
  zeroWindingAdaptiveStartSideBlock 64 0 8 0 0

/-- The second crossing has positive normalized finite-volume mass. -/
theorem actualSecondEvenEvent_mass_pos :
    0 < (zeroWindingMeasure 64).real actualSecondEvenEvent := by
  have hmem : chargedState ∈ actualSecondEvenEvent := by
    exact chargedState_mem_next
  have hp : 0 < zeroWindingMeasure 64 actualSecondEvenEvent :=
    zeroWindingMeasure_pos_of_nonempty 64 ⟨chargedState, hmem⟩
  exact ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _)

/-- The second crossing implies the first positive crossing. -/
theorem actualSecondEvenEvent_subset_firstOdd :
    actualSecondEvenEvent ⊆ actualFirstOddEvent := by
  intro ω hω
  change HasOrderedCrossingsOn (TorusSignedAgreementPath ω) 0 (crossingN 8) 0 1 1
  have hL : 48 * crossingN 8 + 1 < 64 := by norm_num [crossingN]
  apply (torusHasOrderedCrossings_iff ω 0 0 1 1 hL).mpr
  apply HasOrderedCrossings.prefix (show 1 ≤ 2 by omega)
  exact (torusHasOrderedCrossings_iff ω 0 0 1 2 hL).mp hω

/-- The protective event is contained in the odd prefix. -/
theorem actualFirstPrefixBlock_subset_firstOdd :
    actualFirstPrefixBlock ⊆ actualFirstOddEvent := by
  intro ω hω
  have hL : 48 * crossingN 8 + 1 < 64 := by norm_num [crossingN]
  have hsub := zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter
    (L := 64) 0 8 0 0 Set.univ hL ⟨hω, Set.mem_univ ω⟩
  exact hsub.1

/-- The protective event is disjoint from the second crossing. -/
theorem disjoint_actualFirstPrefixBlock_secondEven :
    Disjoint actualFirstPrefixBlock actualSecondEvenEvent := by
  apply Set.disjoint_left.mpr
  intro ω hωB hωN
  have hL : 48 * crossingN 8 + 1 < 64 := by norm_num [crossingN]
  have hd := disjoint_zeroWindingAdaptiveStartSideBlock_inter_next
    (L := 64) 0 8 0 0 Set.univ hL
  apply Set.disjoint_left.mp hd ⟨hωB, Set.mem_univ ω⟩
  exact hωN

/-- In particular, the blocker is contained in the odd-minus-next residual. -/
theorem actualFirstPrefixBlock_subset_residual :
    actualFirstPrefixBlock ⊆ actualFirstOddEvent \ actualSecondEvenEvent := by
  intro ω hω
  exact ⟨actualFirstPrefixBlock_subset_firstOdd hω,
    fun hnext => Set.disjoint_left.mp disjoint_actualFirstPrefixBlock_secondEven hω hnext⟩

/-- The residual after removing the second crossing also has positive mass. -/
theorem actualFirstOddResidual_mass_pos :
    0 < (zeroWindingMeasure 64).real
      (actualFirstOddEvent \ actualSecondEvenEvent) := by
  have hB : 0 < (zeroWindingMeasure 64).real actualFirstPrefixBlock :=
    measureReal_zeroWindingAdaptiveStartSideBlock_flat_pos
  exact hB.trans_le (measureReal_mono actualFirstPrefixBlock_subset_residual
    (measure_ne_top _ _))

/-- Exact non-vacuous finite mass accounting for the next negative crossing.
Both positive terms on the left are realized on the actual zero-winding law. -/
theorem actualSecondEven_add_block_le_firstOdd :
    (zeroWindingMeasure 64).real actualSecondEvenEvent +
        (zeroWindingMeasure 64).real actualFirstPrefixBlock ≤
      (zeroWindingMeasure 64).real actualFirstOddEvent := by
  have haccounting := measureReal_odd_inter_eq_next_add_residual
    (zeroWindingMeasure 64) actualFirstOddEvent actualSecondEvenEvent Set.univ
    actualSecondEvenEvent_subset_firstOdd trivial trivial trivial
  simp only [Set.inter_univ] at haccounting
  have hblock := measureReal_mono actualFirstPrefixBlock_subset_residual
    (measure_ne_top (zeroWindingMeasure 64) (actualFirstOddEvent \ actualSecondEvenEvent))
  linarith

/-- The second-crossing mass is strictly below the odd-stage mass, with both
strictly positive.  No universal multiplicative constant is claimed. -/
theorem actualSecondEven_mass_lt_firstOdd :
    0 < (zeroWindingMeasure 64).real actualSecondEvenEvent ∧
      (zeroWindingMeasure 64).real actualSecondEvenEvent <
        (zeroWindingMeasure 64).real actualFirstOddEvent := by
  refine ⟨actualSecondEvenEvent_mass_pos, ?_⟩
  have haccounting := measureReal_odd_inter_eq_next_add_residual
    (zeroWindingMeasure 64) actualFirstOddEvent actualSecondEvenEvent Set.univ
    actualSecondEvenEvent_subset_firstOdd trivial trivial trivial
  simp only [Set.inter_univ] at haccounting
  have hres := actualFirstOddResidual_mass_pos
  linarith

end
end SquareIce.CrossingFirstMoment.OrderedNextPair.Client

open scoped Classical
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.chargedHeight_first_prefix_negative_extension
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.flatOdd_first_prefix_no_negative_extension
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualFirstOddEvent
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualSecondEvenEvent
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualFirstPrefixBlock
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualSecondEvenEvent_mass_pos
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualSecondEvenEvent_subset_firstOdd
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualFirstPrefixBlock_subset_firstOdd
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.disjoint_actualFirstPrefixBlock_secondEven
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualFirstPrefixBlock_subset_residual
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualFirstOddResidual_mass_pos
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualSecondEven_add_block_le_firstOdd
#print axioms SquareIce.CrossingFirstMoment.OrderedNextPair.Client.actualSecondEven_mass_lt_firstOdd
