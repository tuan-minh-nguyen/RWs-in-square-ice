/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CanonicalOrderedFutureBlockLaw
import SquareIce.Probability.WholeResidualStrongMarkov

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks.Client

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson.NaturalFiltration
open SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks
open SquareIce.FixedTimePoisson.WholeResidualStrongMarkov

/-- A positive-separation instance on the literal canonical rate-two clock.
The middle factor is the whole path on lags `[0,2]`, not its final count. -/
theorem positiveOrderedBlockLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      (canonicalPastPath 1 g, canonicalBlockPath 1 3 g, canonicalFuturePath 3 g))
      ((canonicalPastPathLaw 1).prod
        ((canonicalBlockPathLaw 1 3).prod canonicalCountPathLaw)) rateTwoGapLaw := by
  exact hasLaw_canonicalPastPath_blockPath_futurePath (by norm_num)

/-- The final coordinate of the middle block really is the increment over
`[1,3]`, with rate-two duration two. -/
theorem positiveOrderedBlockEndLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨3 - 1, by simp⟩) (poissonMeasure 4) rateTwoGapLaw := by
  have hfun : (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨3 - 1, by simp⟩) =
      (fun g ↦ count canonicalGap 3 g - count canonicalGap 1 g) := by
    funext g
    exact canonicalBlockPath_end (by norm_num) g
  rw [hfun]
  have h := hasLaw_rateTwo_count_sub (s := (1 : ℝ≥0)) (t := (3 : ℝ≥0))
    (by norm_num) (by norm_num)
  convert h using 1
  congr 1
  apply NNReal.eq
  norm_num

lemma interiorLagMem : (1 : ℝ≥0) ∈ Set.Iic (3 - 1) := by
  change (1 : ℝ≥0) ≤ 3 - 1
  have h : (3 : ℝ≥0) - 1 = 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 3)]
    norm_num
  rw [h]
  norm_num

/-- A strictly interior coordinate of the middle path is nondegenerate.  This
client prevents the block law from being mistaken for a repackaging of just
the endpoint increment: lag `1` has Poisson parameter two. -/
theorem interiorBlockCoordinateLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨1, interiorLagMem⟩)
      (poissonMeasure 2) rateTwoGapLaw := by
  have hfun : (fun g : RateTwoClockSpace ↦
      canonicalBlockPath 1 3 g ⟨1, interiorLagMem⟩) =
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

/-- The corresponding realized three-block law on the same positive interval. -/
theorem positiveRealizedOrderedBlockLawClient :
    HasLaw (fun g : RateTwoClockSpace ↦
      (realizedPastPath 1 g, realizedBlockPath 1 3 g, realizedFuturePath 3 g))
      ((canonicalPastPathLaw 1).prod
        ((canonicalBlockPathLaw 1 3).prod canonicalCountPathLaw)) rateTwoGapLaw := by
  exact hasLaw_realizedPastPath_blockPath_futurePath (by norm_num)

end SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks.Client
