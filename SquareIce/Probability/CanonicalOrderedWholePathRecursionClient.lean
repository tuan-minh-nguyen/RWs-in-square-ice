/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CanonicalOrderedWholePathRecursion
import SquareIce.Probability.WholeResidualStrongMarkov

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks.RecursionClient

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson.NaturalFiltration
open SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks
open SquareIce.FixedTimePoisson.WholeResidualStrongMarkov

/-- Three strictly ordered deterministic times, hence two complete middle
blocks and one complete final future. -/
theorem positiveFourTimeChain : List.IsChain (· ≤ ·) [(1 : ℝ≥0), 3, 6] := by
  norm_num [List.isChain_cons_cons]

/-- The explicit four marginals (past, first block, second block, future) at
strictly separated positive times. -/
theorem positiveFourTimeWholePathLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      (canonicalPastPath 1 g, canonicalBlockPath 1 3 g,
        canonicalBlockPath 3 6 g, canonicalFuturePath 6 g))
      ((canonicalPastPathLaw 1).prod ((canonicalBlockPathLaw 1 3).prod
        ((canonicalBlockPathLaw 3 6).prod canonicalCountPathLaw))) rateTwoGapLaw := by
  exact hasLaw_canonicalPastPath_twoBlockPaths_futurePath (by norm_num) (by norm_num)

/-- The same four whole-path marginals for the actual AE cadlag realization. -/
theorem positiveRealizedFourTimeWholePathLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      (realizedPastPath 1 g, realizedBlockPath 1 3 g,
        realizedBlockPath 3 6 g, realizedFuturePath 6 g))
      ((canonicalPastPathLaw 1).prod ((canonicalBlockPathLaw 1 3).prod
        ((canonicalBlockPathLaw 3 6).prod canonicalCountPathLaw))) rateTwoGapLaw := by
  exact hasLaw_realizedOrderedWholePathTuple 1 [3, 6] positiveFourTimeChain

/-- The realized past through one is independent of both complete later blocks
and the complete final future simultaneously. -/
theorem positiveRealizedFourTimeIndependenceClient :
    IndepFun (realizedPastPath 1) (fun g : RateTwoClockSpace ↦
      (realizedBlockPath 1 3 g, realizedBlockPath 3 6 g,
        realizedFuturePath 6 g)) rateTwoGapLaw := by
  exact indepFun_realizedPastPath_realizedFutureBlockTuple 1 [3, 6]
    positiveFourTimeChain

lemma firstInteriorLagMem : (1 : ℝ≥0) ∈ Set.Iic (3 - 1) := by
  change (1 : ℝ≥0) ≤ 3 - 1
  have h : (3 : ℝ≥0) - 1 = 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 3)]
    norm_num
  rw [h]
  norm_num

lemma secondInteriorLagMem : (2 : ℝ≥0) ∈ Set.Iic (6 - 3) := by
  change (2 : ℝ≥0) ≤ 6 - 3
  have h : (6 : ℝ≥0) - 3 = 3 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num : (3 : ℝ≥0) ≤ 6)]
    norm_num
  rw [h]
  norm_num

/-- A strictly interior coordinate of the first block has Poisson parameter
`2 * 1 = 2`, not merely the endpoint parameter four. -/
theorem firstBlockInteriorLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨1, firstInteriorLagMem⟩)
      (poissonMeasure 2) rateTwoGapLaw := by
  have hfun : (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨1, firstInteriorLagMem⟩) =
      (fun g ↦ count canonicalGap 2 g - count canonicalGap 1 g) := by
    funext g
    change count canonicalGap (1 + (1 : ℝ≥0)) g - count canonicalGap 1 g = _
    norm_num
  rw [hfun]
  have h := hasLaw_rateTwo_count_sub (s := (1 : ℝ≥0)) (t := (2 : ℝ≥0))
    (by norm_num) (by norm_num)
  convert h using 1
  congr 1
  apply NNReal.eq
  norm_num

/-- A strictly interior coordinate of the second block, corresponding to the
literal increment from time three to time five, has parameter four. -/
theorem secondBlockInteriorLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 3 6 g ⟨2, secondInteriorLagMem⟩)
      (poissonMeasure 4) rateTwoGapLaw := by
  have hfun : (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 3 6 g ⟨2, secondInteriorLagMem⟩) =
      (fun g ↦ count canonicalGap 5 g - count canonicalGap 3 g) := by
    funext g
    change count canonicalGap (3 + (2 : ℝ≥0)) g - count canonicalGap 3 g = _
    norm_num
  rw [hfun]
  have h := hasLaw_rateTwo_count_sub (s := (3 : ℝ≥0)) (t := (5 : ℝ≥0))
    (by norm_num) (by norm_num)
  convert h using 1
  congr 1
  apply NNReal.eq
  norm_num

/-- Two strictly interior coordinates in two different blocks have the exact
nondegenerate product law `Poisson(2) × Poisson(4)`.  This is a finite
projection of the whole-path statement, not a substitute for it. -/
theorem twoInteriorCoordinatesJointLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      (canonicalBlockPath 1 3 g ⟨1, firstInteriorLagMem⟩,
        canonicalBlockPath 3 6 g ⟨2, secondInteriorLagMem⟩))
      ((poissonMeasure 2).prod (poissonMeasure 4)) rateTwoGapLaw := by
  have htail : List.IsChain (· ≤ ·) [(3 : ℝ≥0), 6] := by
    norm_num [List.isChain_cons_cons]
  have hi := indepFun_canonicalBlockPath_futureBlockTuple
    (s := (1 : ℝ≥0)) (t := (3 : ℝ≥0)) (by norm_num) [6] htail
  have hc := hi.comp (measurable_pi_apply ⟨1, firstInteriorLagMem⟩)
    ((measurable_pi_apply ⟨2, secondInteriorLagMem⟩).comp measurable_fst)
  have hi' : IndepFun
      (fun g : RateTwoClockSpace ↦ canonicalBlockPath 1 3 g ⟨1, firstInteriorLagMem⟩)
      (fun g ↦ canonicalBlockPath 3 6 g ⟨2, secondInteriorLagMem⟩) rateTwoGapLaw := by
    simpa only [Function.comp_def, futureBlockTuple, id_eq] using hc
  exact hi'.hasLaw_prod firstBlockInteriorLawClient secondBlockInteriorLawClient

end SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks.RecursionClient
