import SquareIce.Probability.CanonicalDisjointIntervalLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

#check @hasLaw_canonical_count_sub
#check @hasLaw_pointMeasure_Ioc
#check @pairwise_disjoint_Ioc_succ
#check @iIndepFun_pointMeasure_Ioc_succ
#check @map_pointMeasure_Ioc_succ_fin
#check @hasLaw_pointMeasure_Ioc_succ_fin
#check @indepFun_pointMeasure_Ioc_of_le
#check @map_pointMeasure_Ioc_pair_of_le

#print axioms hasLaw_canonical_count_sub
#print axioms hasLaw_pointMeasure_Ioc
#print axioms pairwise_disjoint_Ioc_succ
#print axioms iIndepFun_pointMeasure_Ioc_succ
#print axioms map_pointMeasure_Ioc_succ_fin
#print axioms hasLaw_pointMeasure_Ioc_succ_fin
#print axioms indepFun_pointMeasure_Ioc_of_le
#print axioms map_pointMeasure_Ioc_pair_of_le

end SquareIce.FullPlaneWalk.ArrivalPointProcess
