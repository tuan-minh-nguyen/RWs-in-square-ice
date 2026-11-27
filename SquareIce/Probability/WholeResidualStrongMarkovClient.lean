/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.WholeResidualStrongMarkov

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.WholeResidualStrongMarkov.Client

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson.IncrementDeconditioning
open SquareIce.FixedTimePoisson.WholeResidualStrongMarkov

#check @indepFun_prefix_tailFinset_arrival_next
#print axioms indepFun_prefix_tailFinset_arrival_next
#check @indepFun_prefix_arrival_next_tail
#print axioms indepFun_prefix_arrival_next_tail
#check @measure_straddle_prefix_tailFinset_overshoot
#print axioms measure_straddle_prefix_tailFinset_overshoot
#check @hasLaw_tailFinset
#print axioms hasLaw_tailFinset
#check @hasLaw_tailFinset_cond_straddle
#print axioms hasLaw_tailFinset_cond_straddle
#check @hasLaw_prefix_overshoot_tailFinset_cond_straddle
#print axioms hasLaw_prefix_overshoot_tailFinset_cond_straddle
#check @hasLaw_postStraddleGap_cond_straddle
#print axioms hasLaw_postStraddleGap_cond_straddle
#check @indepFun_gapPrefix_postStraddleGap_cond_straddle
#print axioms indepFun_gapPrefix_postStraddleGap_cond_straddle
#check @rateTwo_wholeResidual_conditional_package
#print axioms rateTwo_wholeResidual_conditional_package
#check @hasLaw_rateTwo_count_sub
#print axioms hasLaw_rateTwo_count_sub
#check @rateTwo_conditional_increment_law_and_gapPrefix_indep
#print axioms rateTwo_conditional_increment_law_and_gapPrefix_indep

/-- A positive-length, non-singleton interval client on the actual clock. -/
theorem positiveIntervalClient :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap 3 g - count canonicalGap 1 g)
      (poissonMeasure 4) rateTwoGapLaw := by
  have h := hasLaw_rateTwo_count_sub (s := (1 : ℝ≥0)) (t := (3 : ℝ≥0))
    (by norm_num) (by norm_num)
  convert h using 1
  congr 1
  apply NNReal.eq
  norm_num

#check @positiveIntervalClient
#print axioms positiveIntervalClient

/-- A nonzero straddle-index client for the whole residual and its prefix
independence, not merely a one-time increment law. -/
theorem secondStraddleResidualClient :
    HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap 1 2 i g)
      canonicalGapMeasure rateTwoGapLaw[|straddleEvent canonicalGap 1 2] ∧
    IndepFun (gapPrefix canonicalGap 2)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap 1 2 i g)
      rateTwoGapLaw[|straddleEvent canonicalGap 1 2] := by
  exact rateTwo_wholeResidual_conditional_package (s := (1 : ℝ≥0)) (by norm_num) 2

#check @secondStraddleResidualClient
#print axioms secondStraddleResidualClient

end SquareIce.FixedTimePoisson.WholeResidualStrongMarkov.Client
