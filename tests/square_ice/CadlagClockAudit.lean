import SquareIce.Probability.CadlagClock

open Filter MeasureTheory Set Topology
open SquareIce.FullPlaneWalk

#check @JumpClock.count
#check @JumpClock.lt_jumpTime_count
#check @JumpClock.count_le_of_lt
#check @JumpClock.jumpTime_le_of_lt_count
#check @JumpClock.lt_count_of_jumpTime_le
#check @JumpClock.monotone_count
#check @JumpClock.count_eq_zero_iff
#check @JumpClock.count_eq_succ_iff
#check @JumpClock.count_jumpTime
#check @JumpClock.measurable_count
#check @JumpClock.IsCadlagPath
#check @JumpClock.isCadlagPath_subordinate
#check @JumpClock.IsCadlagPath.const
#check @JumpClock.IsCadlagPath.add
#check @JumpClock.IsCadlagPath.neg
#check @JumpClock.IsCadlagPath.sub
#check @JumpClock.isCadlagPath_of_continuous
#check @JumpClock.integrableOn_Ioc_subordinate
#check @JumpClock.intervalIntegrable_subordinate
#check @JumpClock.holdingStart
#check @JumpClock.holdingTime
#check @JumpClock.integral_subordinate_zero
#check @JumpClock.integral_subordinate_jumpTime
#check @JumpClock.integral_subordinate
#check @JumpClock.regularClock
#check @JumpClock.regularClock_holdingTime
#check @JumpClock.regularClock_count_three_halves
#check @JumpClock.regularClock_integral_three_halves

#print axioms JumpClock.count
#print axioms JumpClock.monotone_count
#print axioms JumpClock.count_eq_zero_iff
#print axioms JumpClock.count_eq_succ_iff
#print axioms JumpClock.count_jumpTime
#print axioms JumpClock.measurable_count
#print axioms JumpClock.isCadlagPath_subordinate
#print axioms JumpClock.intervalIntegrable_subordinate
#print axioms JumpClock.integral_subordinate_zero
#print axioms JumpClock.integral_subordinate_jumpTime
#print axioms JumpClock.integral_subordinate
#print axioms JumpClock.regularClock
#print axioms JumpClock.regularClock_holdingTime
#print axioms JumpClock.regularClock_count_three_halves
#print axioms JumpClock.regularClock_integral_three_halves
