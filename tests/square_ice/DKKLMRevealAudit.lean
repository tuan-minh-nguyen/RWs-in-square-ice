import SquareIce.TorusLimit.DKKLMReveal
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_private_decl " mod:ident decl:ident : command => do
  let id := mkIdent (mkPrivateNameCore mod.getId decl.getId)
  elabCommand (← `(#check @$id))
  elabCommand (← `(#print axioms $id))

#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenEndpoints
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenEndpoints
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mk
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mk
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinSupport
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinSupport
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeSupport
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeSupport
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinValue
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinValue
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeValue
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeValue
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spin_even
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spin_even
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.endpoints_mem
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.endpoints_mem
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.spinEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.edgeEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_spinEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_spinEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_edgeEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_edgeEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_event
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_event
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_eq_inter
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_eq_inter
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.Coordinates
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.Coordinates
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.observation
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.observation
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.prescribed
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.prescribed
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_eq_preimage
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_eq_preimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.measurable_observation
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.measurable_observation
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.measurableSet_event
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.measurableSet_event
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.empty
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.empty
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_empty
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.event_empty
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.positiveEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.positiveEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.negativeEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.negativeEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.closedEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.closedEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_positiveEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_positiveEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_negativeEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_negativeEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_closedEdges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_closedEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_positive_negative
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_positive_negative
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_positive_closed
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_positive_closed
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_negative_closed
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.disjoint_negative_closed
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_signed_partition
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.mem_signed_partition
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.endpoint_spins_eq_of_open
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.endpoint_spins_eq_of_open
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen_positive_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen_positive_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen_negative_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.signedOpen_negative_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.not_signedOpen_of_mem_closed
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.EvenSpinReveal.not_signedOpen_of_mem_closed
#check @SquareIce.TorusLimit.DKKLMAuxiliary.revealWeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.revealWeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.revealNormalizer
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.revealNormalizer
#check @SquareIce.TorusLimit.DKKLMAuxiliary.revealWeight_pos_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.revealWeight_pos_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_ne_zero_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinPMF_ne_zero_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.e8_and_admissible_of_spinStateWeight_ne_zero
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.e8_and_admissible_of_spinStateWeight_ne_zero
#check @SquareIce.TorusLimit.DKKLMAuxiliary.admissible_of_mem_spinPMF_support
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.admissible_of_mem_spinPMF_support
#check @SquareIce.TorusLimit.DKKLMAuxiliary.exists_support_reveal_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.exists_support_reveal_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.tsum_indicator_revealEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.tsum_indicator_revealEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.filter_revealEvent_apply
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.filter_revealEvent_apply
#check @SquareIce.TorusLimit.DKKLMAuxiliary.support_filter_revealEvent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.support_filter_revealEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.boolAgreementScore
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.boolAgreementScore
audit_private_decl SquareIce.TorusLimit.DKKLMReveal SquareIce.TorusLimit.DKKLMAuxiliary.boolAgreementScore_lattice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.card_spinEvenAgreements_eq_sum
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.card_spinEvenAgreements_eq_sum
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreements_card_lattice
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreements_card_lattice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreementWeight_lattice
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.spinEvenAgreementWeight_lattice
