import SquareIce.TorusLimit.DKKLMAuxiliary
import SquareIce.TorusLimit.DKKLMAuxiliaryLaw
import SquareIce.TorusLimit.DKKLMSpinProjection
import SquareIce.TorusLimit.DKKLMSpinLaw
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_private_decl " mod:ident decl:ident : command => do
  let id := mkIdent (mkPrivateNameCore mod.getId decl.getId)
  elabCommand (← `(#check @$id))
  elabCommand (← `(#print axioms $id))

#check @SquareIce.TorusLimit.DKKLMAuxiliary.E8Environment
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.E8Environment
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8EnvironmentFintype
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.e8EnvironmentFintype
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ofZeroWinding
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.ofZeroWinding
audit_private_decl SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.DKKLMAuxiliary.height_add_period
#check @SquareIce.TorusLimit.DKKLMAuxiliary.hasEightPeriodGains_iff_same_residue
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.hasEightPeriodGains_iff_same_residue
#check @SquareIce.TorusLimit.DKKLMAuxiliary.evenDiagonal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.evenDiagonal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.oddDiagonal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.oddDiagonal
audit_private_decl SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.DKKLMAuxiliary.diagonal_has_equal_heights
#check @SquareIce.TorusLimit.DKKLMAuxiliary.evenAgreements
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.evenAgreements
#check @SquareIce.TorusLimit.DKKLMAuxiliary.oddAgreements
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.oddAgreements
#check @SquareIce.TorusLimit.DKKLMAuxiliary.evenAgreements_union_oddAgreements
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.evenAgreements_union_oddAgreements
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Admissible
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Admissible
audit_private_decl SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.DKKLMAuxiliary.admissible_iff_sdiff_subset
#check @SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight_eq_source
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight_eq_source
audit_private_decl SquareIce.TorusLimit.DKKLMAuxiliary SquareIce.TorusLimit.DKKLMAuxiliary.sum_powerset_pow_card
#check @SquareIce.TorusLimit.DKKLMAuxiliary.sum_auxiliaryWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.sum_auxiliaryWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight_one
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.auxiliaryWeight_one

#check @SquareIce.TorusLimit.DKKLMAuxiliary.State
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.State
#check @SquareIce.TorusLimit.DKKLMAuxiliary.ZeroWindingState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.ZeroWindingState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.includeZeroWinding
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.includeZeroWinding
#check @SquareIce.TorusLimit.DKKLMAuxiliary.stateWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.stateWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.normalizer
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.normalizer
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer
#check @SquareIce.TorusLimit.DKKLMAuxiliary.normalizer_eq
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.normalizer_eq
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_eq
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_eq
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.normalizer_pos
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.normalizer_pos
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_one
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingNormalizer_one
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_apply
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.e8PMF_apply
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_apply
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_apply
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_apply
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_apply
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingEvent
audit_private_decl SquareIce.TorusLimit.DKKLMAuxiliaryLaw SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingStateEquiv
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingEvent_meets_support
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingEvent_meets_support
#check @SquareIce.TorusLimit.DKKLMAuxiliary.tsum_indicator_zeroWindingEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.tsum_indicator_zeroWindingEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.filter_zeroWindingEvent_apply
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.filter_zeroWindingEvent_apply
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_map_fst
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_map_fst
#check @SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_arrow_measure
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.zeroWindingPMF_one_arrow_measure

#check @SquareIce.TorusLimit.DKKLMAuxiliary.gaugeHeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.gaugeHeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin_eq_or
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.sign_as_torusSpin
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.evenFace_of_same_residue
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.signPow_half_eq_of_eight_dvd_sub
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin_gaugeHeight_of_same_residue
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin_vertexMod
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin_vertexMod
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.evenDiagonal_properties
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.oddDiagonal_properties
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.diagonal_sign_eq_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_evenAgreements_iff_torusSpin
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_evenAgreements_iff_torusSpin
#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_oddAgreements_iff_torusSpin
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_oddAgreements_iff_torusSpin
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin_gaugeHeight
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.faceSpin_gaugeHeight_zero
audit_private_decl SquareIce.TorusLimit.DKKLMSpinProjection SquareIce.TorusLimit.DKKLMAuxiliary.environment_eq_of_pinned_faceSpins
#check @SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin_injective
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.torusSpin_injective
#check @SquareIce.TorusLimit.DKKLMAuxiliary.SpinState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.SpinState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.toSpinState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.toSpinState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.toSpinState_injective
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.toSpinState_injective
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_apply_toSpinState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_apply_toSpinState

#check @SquareIce.TorusLimit.DKKLMAuxiliary.IsE8SpinField
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.IsE8SpinField
audit_private_decl SquareIce.TorusLimit.DKKLMSpinLaw SquareIce.TorusLimit.DKKLMAuxiliary.exists_periodicLift_eq_of_eight_dvd
#check @SquareIce.TorusLimit.DKKLMAuxiliary.isE8SpinField_iff_exists_torusSpin
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.isE8SpinField_iff_exists_torusSpin
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreements
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreements
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinOddAgreements
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinOddAgreements
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinStateWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinStateWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_apply_eq_weight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_apply_eq_weight
