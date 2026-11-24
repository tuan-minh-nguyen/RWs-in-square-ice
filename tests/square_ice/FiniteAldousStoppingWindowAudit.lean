import SquareIce.Probability.FiniteAldousStoppingWindow

set_option pp.universes true

open SquareIce.FullPlaneWalk.QuenchedJ1.FiniteAldous

#check @finiteRawSigma
#print axioms finiteRawSigma

#check @IsFiniteRawStopping
#print axioms IsFiniteRawStopping

#check @clipFiniteTime
#print axioms clipFiniteTime

#check @FiniteStoppingIncrementCondition
#print axioms FiniteStoppingIncrementCondition

#check @finiteStoppedIncrementSup
#print axioms finiteStoppedIncrementSup

#check @isFiniteRawStopping_const
#print axioms isFiniteRawStopping_const

#check @isFiniteRawStopping_zero
#print axioms isFiniteRawStopping_zero

#check @lintegral_truncated_dist_le_of_tail
#print axioms lintegral_truncated_dist_le_of_tail

#check @finiteStoppedIncrementSup_le
#print axioms finiteStoppedIncrementSup_le

#check @exists_pos_eventually_finite_stopping_increment_bound
#print axioms exists_pos_eventually_finite_stopping_increment_bound

#check @exists_pos_eventually_finite_stopped_lintegral_le
#print axioms exists_pos_eventually_finite_stopped_lintegral_le

#check @exists_pos_eventually_finiteStoppedIncrementSup_le
#print axioms exists_pos_eventually_finiteStoppedIncrementSup_le

#check @tendsto_limsup_finiteStoppedIncrementSup
#print axioms tendsto_limsup_finiteStoppedIncrementSup
