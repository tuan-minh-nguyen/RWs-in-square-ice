/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairBaseResponse

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option autoImplicit false

/- Full-@ signatures and individual axiom reports for every source declaration. -/

open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse

#check @fairBaseNeZeroM
#print axioms fairBaseNeZeroM

#check @fairBaseNeZeroN
#print axioms fairBaseNeZeroN

#check @fairBaseOffsetProbability
#print axioms fairBaseOffsetProbability

#check @fairBaseJointProbability
#print axioms fairBaseJointProbability

#check @fairEnvironmentProjection
#print axioms fairEnvironmentProjection

#check @measurePreserving_fairEnvironmentProjection
#print axioms measurePreserving_fairEnvironmentProjection

#check @fairEnvironmentInclusion
#print axioms fairEnvironmentInclusion

#check @fairEnvironmentInclusionL
#print axioms fairEnvironmentInclusionL

#check @fairEnvironmentMarginal
#print axioms fairEnvironmentMarginal

#check @coeFn_fairEnvironmentInclusionL
#print axioms coeFn_fairEnvironmentInclusionL

#check @norm_fairEnvironmentInclusionL_apply
#print axioms norm_fairEnvironmentInclusionL_apply

#check @fairEnvironmentInclusionL_norm_le
#print axioms fairEnvironmentInclusionL_norm_le

#check @fairEnvironmentMarginal_norm_le
#print axioms fairEnvironmentMarginal_norm_le

#check @norm_fairEnvironmentMarginal_apply_le
#print axioms norm_fairEnvironmentMarginal_apply_le

#check @fairEnvironmentMarginal_fairEnvironmentInclusionL
#print axioms fairEnvironmentMarginal_fairEnvironmentInclusionL

#check @fairJointTranslateL
#print axioms fairJointTranslateL

#check @coeFn_fairJointTranslateL
#print axioms coeFn_fairJointTranslateL

#check @fairJointTranslateL_fairEnvironmentInclusionL
#print axioms fairJointTranslateL_fairEnvironmentInclusionL

#check @fairJointTranslateL_apply_neg
#print axioms fairJointTranslateL_apply_neg

#check @fairJointTranslateL_surjective
#print axioms fairJointTranslateL_surjective

#check @fairJointTranslateUnitary
#print axioms fairJointTranslateUnitary

#check @adjoint_fairJointTranslateL
#print axioms adjoint_fairJointTranslateL

#check @fairEnvironmentMarginal_commute_translate
#print axioms fairEnvironmentMarginal_commute_translate

#check @augmentedTiledPotentialL2
#print axioms augmentedTiledPotentialL2

#check @coeFn_augmentedTiledPotentialL2
#print axioms coeFn_augmentedTiledPotentialL2

#check @norm_augmentedTiledPotentialL2_sq
#print axioms norm_augmentedTiledPotentialL2_sq

#check @augmentedResidualZL2OfFiniteRange
#print axioms augmentedResidualZL2OfFiniteRange

#check @coeFn_augmentedResidualZL2OfFiniteRange
#print axioms coeFn_augmentedResidualZL2OfFiniteRange

#check @norm_augmentedResidualZL2OfFiniteRange_sq
#print axioms norm_augmentedResidualZL2OfFiniteRange_sq

#check @fairBaseOffsetProbability₂
#print axioms fairBaseOffsetProbability₂

#check @fairBaseJointProbability₂
#print axioms fairBaseJointProbability₂

#check @fairTiledTrial
#print axioms fairTiledTrial

#check @fairTiledResidualZero
#print axioms fairTiledResidualZero

#check @fairTiledResidualOne
#print axioms fairTiledResidualOne

#check @norm_fairTiledTrial_sq_le
#print axioms norm_fairTiledTrial_sq_le

#check @norm_fairTiledResidualZero_sq_le
#print axioms norm_fairTiledResidualZero_sq_le

#check @norm_fairTiledResidualOne_sq_le
#print axioms norm_fairTiledResidualOne_sq_le

#check @fairJointTranslateL_augmentedTiledPotentialL2
#print axioms fairJointTranslateL_augmentedTiledPotentialL2

#check @translateL_fairTiledTrial
#print axioms translateL_fairTiledTrial

#check @two_scaled_hMinusEnergy_fairTiledTrial_le
#print axioms two_scaled_hMinusEnergy_fairTiledTrial_le

#check @cumulativeBaseOffsetProbability
#print axioms cumulativeBaseOffsetProbability

#check @cumulativeBaseJointProbability
#print axioms cumulativeBaseJointProbability

#check @cumulativeFairDatum
#print axioms cumulativeFairDatum

#check @cumulativeFairTrial
#print axioms cumulativeFairTrial

#check @cumulativeFairResidualZero
#print axioms cumulativeFairResidualZero

#check @cumulativeFairResidualOne
#print axioms cumulativeFairResidualOne

#check @two_scaled_hMinusEnergy_cumulativeFairTrial_le_commonScale
#print axioms two_scaled_hMinusEnergy_cumulativeFairTrial_le_commonScale
