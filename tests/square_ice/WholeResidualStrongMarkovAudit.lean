/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce
import SquareIce.Probability.WholeResidualStrongMarkovClient

/-! Full-root signatures and axioms, relocated from the member client. -/

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson.WholeResidualStrongMarkov
open SquareIce.FixedTimePoisson.WholeResidualStrongMarkov.Client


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
#check @positiveIntervalClient
#print axioms positiveIntervalClient
#check @secondStraddleResidualClient
#print axioms secondStraddleResidualClient
