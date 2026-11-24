import SquareIce.Components.SaturatedActualDyadicBand

open SquareIce SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.AEActualBandData

#check @OddFaceIndex
#check @reindex
#check @reindex_seed
#check @reindex_scale
#check @components_reindex
#check @value_reindex
#check @saturated
#check @saturated_seed
#check @IsSeedSaturated
#check @saturated_isSeedSaturated
#check @saturatedOfDKKLMRadiusTail
#check @saturatedOfDKKLMRadiusTail_isSeedSaturated
#check @oddFaceTranslate
#check @value_translate_of_isSeedSaturated
#check @BoundedEvenCovariantFaceField
#check @BoundedEvenCovariantFaceField.mk
#check @BoundedEvenCovariantFaceField.toFun
#check @BoundedEvenCovariantFaceField.measurable_toFun
#check @BoundedEvenCovariantFaceField.bound
#check @BoundedEvenCovariantFaceField.norm_le
#check @BoundedEvenCovariantFaceField.covariant
#check @toBoundedEvenCovariantFaceField
#check @toBoundedEvenCovariantFaceField_apply
#check @dyadicScale
#check @dyadicScale_pos
#check @two_mul_dyadicScale
#check @dyadicScale_zero
#check @dyadicScale_succ
#check @strictMono_dyadicScale
#check @two_mul_dyadicScale_eq_succ
#check @exists_mem_dyadicScale
#check @mem_dyadicScale_unique
#check @dyadicBand
#check @dyadicBand_scale
#check @dyadicEvenField
#check @exists_isActiveAt_dyadicBand
#check @isActiveAt_dyadicBand_unique
#check @saturatedSummand
#check @completeCylinder
#check @actualSigns
#check @completeCylinder_eq_fullCylinder
#check @dyadicCylinderBand
#check @dyadicPartialCylinder
#check @CylinderExhausted
#check @sum_range_dyadic_eq_summand
#check @dyadicPartialCylinder_eq_complete
#check @activeBandLevel
#check @activeBandLevel_eq_of_isActiveAt
#check @cylinderExhaustionLevel
#check @cylinderExhausted_exhaustionLevel
#check @CylinderExhausted.mono
#check @tendsto_dyadicPartialCylinder
#check @tendsto_dyadicPartialCylinder_fullCylinder

#print axioms OddFaceIndex
#print axioms reindex
#print axioms reindex_seed
#print axioms reindex_scale
#print axioms components_reindex
#print axioms value_reindex
#print axioms saturated
#print axioms saturated_seed
#print axioms IsSeedSaturated
#print axioms saturated_isSeedSaturated
#print axioms saturatedOfDKKLMRadiusTail
#print axioms saturatedOfDKKLMRadiusTail_isSeedSaturated
#print axioms oddFaceTranslate
#print axioms value_translate_of_isSeedSaturated
#print axioms BoundedEvenCovariantFaceField
#print axioms BoundedEvenCovariantFaceField.mk
#print axioms BoundedEvenCovariantFaceField.toFun
#print axioms BoundedEvenCovariantFaceField.measurable_toFun
#print axioms BoundedEvenCovariantFaceField.bound
#print axioms BoundedEvenCovariantFaceField.norm_le
#print axioms BoundedEvenCovariantFaceField.covariant
#print axioms toBoundedEvenCovariantFaceField
#print axioms toBoundedEvenCovariantFaceField_apply
#print axioms dyadicScale
#print axioms dyadicScale_pos
#print axioms two_mul_dyadicScale
#print axioms dyadicScale_zero
#print axioms dyadicScale_succ
#print axioms strictMono_dyadicScale
#print axioms two_mul_dyadicScale_eq_succ
#print axioms exists_mem_dyadicScale
#print axioms mem_dyadicScale_unique
#print axioms dyadicBand
#print axioms dyadicBand_scale
#print axioms dyadicEvenField
#print axioms exists_isActiveAt_dyadicBand
#print axioms isActiveAt_dyadicBand_unique
#print axioms saturatedSummand
#print axioms completeCylinder
#print axioms actualSigns
#print axioms completeCylinder_eq_fullCylinder
#print axioms dyadicCylinderBand
#print axioms dyadicPartialCylinder
#print axioms CylinderExhausted
#print axioms sum_range_dyadic_eq_summand
#print axioms dyadicPartialCylinder_eq_complete
#print axioms activeBandLevel
#print axioms activeBandLevel_eq_of_isActiveAt
#print axioms cylinderExhaustionLevel
#print axioms cylinderExhausted_exhaustionLevel
#print axioms CylinderExhausted.mono
#print axioms tendsto_dyadicPartialCylinder
#print axioms tendsto_dyadicPartialCylinder_fullCylinder
