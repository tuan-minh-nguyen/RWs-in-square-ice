/- Full-root and countable-union client audit. -/
import SquareIce
import SquareIce.Probability.CanonicalCountableUnionJointLawClient

open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FullPlaneWalk.ArrivalPointProcess.CountableUnionClient

#check @iIndepFun_pointMeasure_Ioc_of_pairwise_disjoint
#print axioms iIndepFun_pointMeasure_Ioc_of_pairwise_disjoint
#check @pointMeasure_iUnion_Ioc_countable
#print axioms pointMeasure_iUnion_Ioc_countable
#check @iIndepFun_blockTsum
#print axioms iIndepFun_blockTsum
#check @pairwise_disjoint_Ioc_of_countable_flat_left
#print axioms pairwise_disjoint_Ioc_of_countable_flat_left
#check @iIndepFun_pointMeasure_iUnion_Ioc_countable
#print axioms iIndepFun_pointMeasure_iUnion_Ioc_countable
#check @map_pointMeasure_iUnion_Ioc_countable
#print axioms map_pointMeasure_iUnion_Ioc_countable
#check @prob_pointMeasure_iUnion_Ioc_countable_eq_zero
#print axioms prob_pointMeasure_iUnion_Ioc_countable_eq_zero

#check @dyadicLeft
#print axioms dyadicLeft
#check @dyadicRight
#print axioms dyadicRight
#check @dyadicUnion
#print axioms dyadicUnion
#check @shiftedDyadicUnion
#print axioms shiftedDyadicUnion
#check @dyadicLeft_lt_right
#print axioms dyadicLeft_lt_right
#check @dyadicRight_le_one
#print axioms dyadicRight_le_one
#check @pairwise_disjoint_dyadicIoc
#print axioms pairwise_disjoint_dyadicIoc
#check @dyadic_disjoint_shifted
#print axioms dyadic_disjoint_shifted
#check @dyadic_length
#print axioms dyadic_length
#check @summable_dyadic_length
#print axioms summable_dyadic_length
#check @tsum_dyadic_length
#print axioms tsum_dyadic_length
#check @prob_dyadicUnion_eq_zero
#print axioms prob_dyadicUnion_eq_zero
#check @indepFun_dyadicUnion_shiftedDyadicUnion
#print axioms indepFun_dyadicUnion_shiftedDyadicUnion
