/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairOmittedDual

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option autoImplicit false

/- Full-@ signatures and individual axiom reports for every source declaration. -/

open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual

#check @fairDualFactOneLeFour
#print axioms fairDualFactOneLeFour

#check @fairDualOffsetProbability
#print axioms fairDualOffsetProbability

#check @fairDualJointProbability
#print axioms fairDualJointProbability

#check @integral_four_average_le
#print axioms integral_four_average_le

#check @integrable_four_of_bound
#print axioms integrable_four_of_bound

#check @coeFn_fairEnvironmentMarginal
#print axioms coeFn_fairEnvironmentMarginal

#check @coeFn_fairEnvironmentMarginal_of_ae
#print axioms coeFn_fairEnvironmentMarginal_of_ae

#check @fairMarginalTrialValue
#print axioms fairMarginalTrialValue

#check @measurable_fairMarginalTrialValue
#print axioms measurable_fairMarginalTrialValue

#check @norm_fairMarginalTrialValue_le
#print axioms norm_fairMarginalTrialValue_le

#check @fairMarginalTrialL4
#print axioms fairMarginalTrialL4

#check @coeFn_fairMarginalTrialL4
#print axioms coeFn_fairMarginalTrialL4

#check @fourToTwo_fairMarginalTrialL4
#print axioms fourToTwo_fairMarginalTrialL4

#check @fairMarginalTrialValue_four_le
#print axioms fairMarginalTrialValue_four_le

#check @integral_fairMarginalTrialValue_four_le
#print axioms integral_fairMarginalTrialValue_four_le

#check @fairMarginalTrialL4_norm_sq_le_augmented
#print axioms fairMarginalTrialL4_norm_sq_le_augmented

#check @fairCutoffFaceValue
#print axioms fairCutoffFaceValue

#check @measurable_fairCutoffFaceValue
#print axioms measurable_fairCutoffFaceValue

#check @norm_fairCutoffFaceValue_le
#print axioms norm_fairCutoffFaceValue_le

#check @fairCutoffFaceValue_translate
#print axioms fairCutoffFaceValue_translate

#check @fairCutoffFace
#print axioms fairCutoffFace

#check @fairOmittedN4
#print axioms fairOmittedN4

#check @fairOmittedN2
#print axioms fairOmittedN2

#check @fairOmittedResidual
#print axioms fairOmittedResidual

#check @fairOmittedN4_nonneg
#print axioms fairOmittedN4_nonneg

#check @fairOmittedResidual_eq_full_sub_cutoff
#print axioms fairOmittedResidual_eq_full_sub_cutoff

#check @four_scaledStreamDualEnergy_fairOmittedResidual_le
#print axioms four_scaledStreamDualEnergy_fairOmittedResidual_le
