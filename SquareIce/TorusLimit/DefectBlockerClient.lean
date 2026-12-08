import SquareIce.TorusLimit.DefectBlocker

set_option autoImplicit false
set_option warningAsError true

/-!
# One-step and non-vacuity clients for the two-defect uniform blocker

These are local retained-class consequences, not an all-fibre or recursive
exponential estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedDefectUniformBlocker

noncomputable section

local instance twoDefectNonemptyClient : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨twoDefectState⟩

/-- The retained two-defect class has a genuine next-negative-pair member. -/
theorem twoDefectState_mem_next_inter_topPath :
    twoDefectState ∈ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
      {ω | topPathPresent ω} :=
  ⟨twoDefectState_mem_next, topPathPresent_twoDefectState⟩

/-- The related flat member of the same retained class does not have the next
negative pair, so the class and its next-event outcome are both nontrivial. -/
theorem flatBlockState_not_mem_next_inter_topPath :
    flatBlockState ∉ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
      {ω | topPathPresent ω} := by
  intro h
  exact flatBlockState_not_mem_next h.1

/-- Division-free form of the exact one-half blocker estimate on the fixed
retained fibre. -/
theorem half_mul_odd_inter_topPath_twoDefect_eq_blocker :
    (1 : ℝ) / 2 *
        (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
          (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
            {ω | topPathPresent ω}) =
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 ∩
          {ω | topPathPresent ω}) := by
  rw [measureReal_odd_inter_topPath_twoDefect_eq_one,
    measureReal_blocker_inter_topPath_twoDefect_eq_half, mul_one]

/-- The next negative pair has conditional mass at most one half on the fixed
retained fibre. The other half is the uniform legal-flip blocker. -/
theorem next_inter_topPath_twoDefect_le_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
        {ω | topPathPresent ω}) ≤ (1 : ℝ) / 2 := by
  let μ := (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure
  let O := torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1
  let N := torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2
  let E : Set (ZeroWindingEnvironment 64) := {ω | topPathPresent ω}
  let B := zeroWindingAdaptiveStartSideBlock 64 0 8 0 0
  have hNO : N ⊆ O := by
    intro η hη
    dsimp [N, O] at hη ⊢
    change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 2 at hη
    change HasOrderedCrossingsOn (TorusSignedAgreementPath η) 0 (crossingN 8) 0 1 1
    rw [torusHasOrderedCrossings_iff η 0 0 1 1 (by norm_num [crossingN])]
    apply HasOrderedCrossings.prefix (show 1 ≤ 2 by omega)
    exact (torusHasOrderedCrossings_iff η 0 0 1 2 (by norm_num [crossingN])).mp hη
  have haccounting := measureReal_odd_inter_eq_next_add_residual μ O N E hNO
    MeasurableSet.of_discrete MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hsub : B ∩ E ⊆ O ∩ E := by
    exact zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter
      0 8 0 0 E (by norm_num [crossingN])
  have hdis : Disjoint (B ∩ E) N := by
    simpa [B, N, E] using
      (disjoint_zeroWindingAdaptiveStartSideBlock_inter_next
        0 8 0 0 E (by norm_num [crossingN]))
  have hbres : B ∩ E ⊆ (O ∩ E) \ N := by
    intro η hη
    exact ⟨hsub hη, fun hηN => Set.disjoint_left.mp hdis hη hηN⟩
  have hb := measureReal_mono hbres (measure_ne_top μ ((O ∩ E) \ N))
  change μ.real (B ∩ E) ≤ μ.real ((O ∩ E) \ N) at hb
  change μ.real (O ∩ E) = μ.real (N ∩ E) + μ.real ((O ∩ E) \ N) at haccounting
  change μ.real (N ∩ E) ≤ (1 : ℝ) / 2
  have hB : μ.real (B ∩ E) = (1 : ℝ) / 2 := by
    simpa only [μ, B, E] using measureReal_blocker_inter_topPath_twoDefect_eq_half
  have hO : μ.real (O ∩ E) = 1 := by
    simpa only [μ, O, E] using measureReal_odd_inter_topPath_twoDefect_eq_one
  rw [hB] at hb
  rw [hO] at haccounting
  linarith

/-- Positive-denominator form of the next-event upper bound on the fixed
retained class. -/
theorem next_inter_topPath_div_odd_inter_topPath_twoDefect_le_half :
    (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
          {ω | topPathPresent ω}) /
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
          {ω | topPathPresent ω}) ≤ (1 : ℝ) / 2 := by
  rw [measureReal_odd_inter_topPath_twoDefect_eq_one, div_one]
  exact next_inter_topPath_twoDefect_le_half

/-- The same one-step next-pair estimate on the stable adaptive path-cell
observation, which does not reveal the subsequent start history. -/
theorem adaptive_next_inter_topPath_div_odd_inter_topPath_twoDefect_le_half :
    (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 ∩
          {ω | topPathPresent ω}) /
      (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).toMeasure.real
        (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 1 ∩
          {ω | topPathPresent ω}) ≤ (1 : ℝ) / 2 := by
  rw [topPathAdaptiveLaw_twoDefect_eq_fixed]
  exact next_inter_topPath_div_odd_inter_topPath_twoDefect_le_half

end
end SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client

open scoped Classical
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.twoDefectState_mem_next_inter_topPath
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.flatBlockState_not_mem_next_inter_topPath
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.half_mul_odd_inter_topPath_twoDefect_eq_blocker
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.next_inter_topPath_twoDefect_le_half
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.next_inter_topPath_div_odd_inter_topPath_twoDefect_le_half
#print axioms SquareIce.TorusLimit.ExposedDefectUniformBlocker.Client.adaptive_next_inter_topPath_div_odd_inter_topPath_twoDefect_le_half
