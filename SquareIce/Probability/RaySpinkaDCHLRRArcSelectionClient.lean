import SquareIce.Probability.RaySpinkaDCHLRRArcSelection
import SquareIce.Probability.RaySpinkaDCHLRRInterlacingClient

/-!
# Actual-source client for signed achieving-path selection

The client uses the existing isolated odd vertex with symmetric boundary
`[-2,2]`.  Its uniform signed law has genuinely distinct negative and positive
configurations.  Eight (here equal) arcs cover the starting vertex.  The base
failure itself is used as `p`, with `C=1`; this makes the predecessor estimate
an equality.  The resulting selected-arc lower bound is proved strictly
positive.  Thus the real-power composition is checked on a nonvacuous actual
source law, not on an abstract weighted measure or an event with probability
zero.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCHLRRArcSelection.Client

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinkaPlanarFKG.Client
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.AbsoluteCrossingSelection.Client
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCHLRRInterlacing
open SquareIce.RaySpinka.DCHLRRInterlacing.Client
open SquareIce.RaySpinka.DCHLRRArcSelection

noncomputable section

/-- Eight genuine starting arcs on the one-point source domain. -/
def eightArc : Fin 8 → Set oddPoint := fun _ => Set.univ

lemma eightArc_cover : (Set.univ : Set oddPoint) = ⋃ i, eightArc i := by
  ext v
  constructor
  · intro _
    exact Set.mem_iUnion.mpr ⟨0, Set.mem_univ v⟩
  · intro _
    exact Set.mem_univ v

/-- The unchanged negative achieving event on the client source. -/
def baseNegative : Set (SignedHom source) :=
  negativeAchievingEvent source Set.univ Set.univ
    (fun _ => True) pointRelation Set.univ

/-- The candidate selected events retain every part of the path predicate. -/
def branchNegative (i : Fin 8) : Set (SignedHom source) :=
  negativeAchievingEvent source Set.univ Set.univ
    (fun _ => True) pointRelation (eightArc i)

lemma branchNegative_eq_base (i : Fin 8) : branchNegative i = baseNegative := by
  rfl

/-- The explicit height `-2` source configuration has an achieving singleton
path from every candidate arc. -/
theorem negativeTwo_mem_branch (i : Fin 8) : negativeTwo ∈ branchNegative i := by
  exact negativeTwo_mem_negativeAchieving

/-- In particular the base event is inhabited by an actual source element. -/
theorem negativeTwo_mem_base : negativeTwo ∈ baseNegative := by
  exact negativeTwo_mem_negativeAchieving

/-- The positive height-two configuration is genuinely outside the event. -/
theorem positiveTwo_not_mem_base : positiveTwo ∉ baseNegative := by
  exact positiveTwo_not_mem_negativeAchieving

/-- An explicit singleton term gives strictly positive mass under the actual
normalized uniform source measure. -/
theorem baseNegative_probability_pos :
    0 < (planarSignedUniformMeasure source).real baseNegative := by
  rw [planarSignedUniformMeasure_real]
  apply div_pos
  · have hsingle : eventIndicator baseNegative negativeTwo ≤
        ∑ h : SignedHom source, eventIndicator baseNegative h := by
      apply Finset.single_le_sum
        (fun x _ => by
          unfold eventIndicator
          split <;> norm_num)
        (Finset.mem_univ negativeTwo)
    rw [eventIndicator_of_mem negativeTwo_mem_base] at hsingle
    exact lt_of_lt_of_le zero_lt_one hsingle
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SignedHom source))

/-- Use the genuine base failure as the probability parameter in the source
estimate. -/
noncomputable def selectionP : ℝ :=
  1 - (planarSignedUniformMeasure source).real baseNegative

lemma selectionP_nonneg : 0 ≤ selectionP :=
  sub_nonneg.mpr measureReal_le_one

/-- Since the explicit negative path has positive mass, the client parameter
is strictly below one; the final lower bound is therefore not vacuous. -/
lemma selectionP_lt_one : selectionP < 1 := by
  dsimp [selectionP]
  linarith [baseNegative_probability_pos]

lemma selectionP_base_estimate :
    1 - selectionP ^ ((1 : ℝ)⁻¹) ≤
      (planarSignedUniformMeasure source).real baseNegative := by
  norm_num [selectionP, Real.rpow_one]

/-- The eight-arc theorem instantiated with the actual uniform source law,
actual singleton achieving paths, `C=1`, and the nonvacuous base failure. -/
theorem actual_eight_arc_selection :
    ∃ i, 1 - selectionP ^ ((8 * (1 : ℝ))⁻¹) ≤
      (planarSignedUniformMeasure source).real (branchNegative i) := by
  apply exists_negativeAchieving_one_sub_le_rpow_eight source source_Bpos_empty
    Set.univ Set.univ (fun _ => True) pointRelation Set.univ eightArc eightArc_cover
    selectionP 1 selectionP_nonneg (by norm_num)
  exact selectionP_base_estimate

/-- The selected probability is strictly positive, verifying that the client
exercises a nonzero estimate. -/
theorem actual_eight_arc_selection_positive :
    ∃ i, 0 < (planarSignedUniformMeasure source).real (branchNegative i) := by
  obtain ⟨i, hi⟩ := actual_eight_arc_selection
  refine ⟨i, ?_⟩
  have hpow : selectionP ^ ((8 * (1 : ℝ))⁻¹) < 1 :=
    Real.rpow_lt_one selectionP_nonneg selectionP_lt_one (by norm_num)
  linarith

/-- Positive/negative probability transport on the actual law, with no change
of path geometry or relation. -/
theorem actual_flip_probability (i : Fin 8) :
    (planarSignedUniformMeasure source).real
        (positiveAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation (eightArc i)) =
      (planarSignedUniformMeasure source).real (branchNegative i) := by
  exact positiveAchieving_probability_eq_negative source source_Bpos_empty
    Set.univ Set.univ (fun _ => True) pointRelation (eightArc i)

/-- Exact source FKG applied to the positive counterpart of two selected
branches. -/
theorem actual_positive_branch_fkg (i j : Fin 8) :
    (planarSignedUniformMeasure source).real
        (positiveAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation (eightArc i)) *
      (planarSignedUniformMeasure source).real
        (positiveAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation (eightArc j)) ≤
    (planarSignedUniformMeasure source).real
      (positiveAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation (eightArc i) ∩
        positiveAchievingEvent source Set.univ Set.univ
          (fun _ => True) pointRelation (eightArc j)) := by
  exact planarSignedUniformMeasure_fkg source
    (increasing_positiveAchievingEvent source Set.univ Set.univ
      (fun _ => True) pointRelation (eightArc i))
    (increasing_positiveAchievingEvent source Set.univ Set.univ
      (fun _ => True) pointRelation (eightArc j))

/-- The client's base event is downward closed by its defining path rule. -/
lemma baseNegative_decreasing : DecreasingEvent baseNegative := by
  exact decreasing_negativeAchievingEvent source Set.univ Set.univ
    (fun _ => True) pointRelation Set.univ

/-- On the actual source, four copies of the negative achieving event realize
the decreasing-FKG product theorem without changing their geometry. -/
theorem actual_negative_pow_four_le_inter :
    (planarSignedUniformMeasure source).real baseNegative ^ 4 ≤
      (planarSignedUniformMeasure source).real
        (baseNegative ∩ baseNegative ∩ baseNegative ∩ baseNegative) := by
  exact pow_four_le_four_inter_of_decreasing source source_Bpos_empty
    baseNegative baseNegative baseNegative baseNegative
    baseNegative_decreasing baseNegative_decreasing baseNegative_decreasing
    baseNegative_decreasing (le_refl _) (le_refl _) (le_refl _)

/-- An actual instance of the (4.4) lower bound.  Empty bridging events put the
client on the non-(4.3) branch; the four genuine negative events and their
FKG product estimate are unchanged and nontrivial. -/
theorem actual_bridge_preparation_lower :
    (1 / 3 : ℝ) * (planarSignedUniformMeasure source).real baseNegative ^ 4 ≤
      (planarSignedUniformMeasure source).real
        (bridgePreparationEvent baseNegative baseNegative baseNegative
          baseNegative ∅ ∅) := by
  apply one_third_pow_four_le_bridgePreparation_of_decreasing source
    source_Bpos_empty baseNegative baseNegative baseNegative baseNegative ∅ ∅
  · exact baseNegative_decreasing
  · exact baseNegative_decreasing
  · exact baseNegative_decreasing
  · exact baseNegative_decreasing
  · exact le_refl _
  · exact le_refl _
  · exact le_refl _
  · simp only [measureReal_empty, max_self]
    positivity

/-- The above preparation bound is nonzero, not a formal `0 ≤ 0` test. -/
theorem actual_bridge_preparation_positive :
    0 < (1 / 3 : ℝ) *
      (planarSignedUniformMeasure source).real baseNegative ^ 4 := by
  have hp := baseNegative_probability_pos
  positivity

end
end SquareIce.RaySpinka.DCHLRRArcSelection.Client
