import SquareIce.Probability.CanonicalFiniteUnionLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

open SquareIce.FullPlaneWalk.ArrivalPointProcess

set_option pp.universes true in
#check @hasLaw_sum_map_cast_poissonMeasure
set_option pp.universes true in
#check @pointMeasure_iUnion_Ioc
set_option pp.universes true in
#check @hasLaw_pointMeasure_iUnion_Ioc
set_option pp.universes true in
#check @prob_pointMeasure_iUnion_Ioc_eq_zero

#print axioms SquareIce.FullPlaneWalk.ArrivalPointProcess.hasLaw_sum_map_cast_poissonMeasure
#print axioms SquareIce.FullPlaneWalk.ArrivalPointProcess.pointMeasure_iUnion_Ioc
#print axioms SquareIce.FullPlaneWalk.ArrivalPointProcess.hasLaw_pointMeasure_iUnion_Ioc
#print axioms SquareIce.FullPlaneWalk.ArrivalPointProcess.prob_pointMeasure_iUnion_Ioc_eq_zero
