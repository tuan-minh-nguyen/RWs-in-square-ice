import SquareIce.TorusLimit.DKKLMCrossDomainMarkovClient

set_option warningAsError true

/-! Import-only signature and recursive axiom audit for every new declaration. -/

open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.CrossDomainClient

#check isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support
#print axioms isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support

#check isE8WindowExteriorEvent_openBoundary_inter_interior_of_support
#print axioms isE8WindowExteriorEvent_openBoundary_inter_interior_of_support

#check e8PMF_crossDomain_interior_conditional
#print axioms e8PMF_crossDomain_interior_conditional

#check e8PMF_crossDomain_interior_conditional_bothZero
#print axioms e8PMF_crossDomain_interior_conditional_bothZero

#check zeroWindingPMF_openBoundary_decreasing_comparison_exterior
#print axioms zeroWindingPMF_openBoundary_decreasing_comparison_exterior

#check zeroWindingPMF_twoDomain_openBoundary_decreasing_comparison_exterior
#print axioms zeroWindingPMF_twoDomain_openBoundary_decreasing_comparison_exterior

#check largerCircuit
#print axioms largerCircuit

#check nearbyEvenCentre_finiteSeed
#print axioms nearbyEvenCentre_finiteSeed

#check largerCircuit_eq
#print axioms largerCircuit_eq

#check outerCircuit_eq
#print axioms outerCircuit_eq

#check innerCircuit_eq
#print axioms innerCircuit_eq

#check centredDiamond_disjoint_of_radius_ne
#print axioms centredDiamond_disjoint_of_radius_ne

#check inner_larger_disjoint
#print axioms inner_larger_disjoint

#check outer_larger_disjoint
#print axioms outer_larger_disjoint

#check largerShape
#print axioms largerShape

#check largerCircuit_flatOdd
#print axioms largerCircuit_flatOdd

#check largerCircuit_mem_window
#print axioms largerCircuit_mem_window

#check largerPlusPoint
#print axioms largerPlusPoint

#check largerMinusPoint
#print axioms largerMinusPoint

#check largerPlusPoint_mem_circuit
#print axioms largerPlusPoint_mem_circuit

#check largerMinusPoint_mem_circuit
#print axioms largerMinusPoint_mem_circuit

#check largerPlus
#print axioms largerPlus

#check largerMinus
#print axioms largerMinus

#check largerPlus_subset
#print axioms largerPlus_subset

#check largerMinus_subset
#print axioms largerMinus_subset

#check largerLabels_cover
#print axioms largerLabels_cover

#check largerPlus_head
#print axioms largerPlus_head

#check largerMinus_second
#print axioms largerMinus_second

#check largerSecond_not_plus
#print axioms largerSecond_not_plus

#check largerDomain
#print axioms largerDomain

#check largerDomain_interiorMargin
#print axioms largerDomain_interiorMargin

#check largerDomain_circuitBoundaryGeometry
#print axioms largerDomain_circuitBoundaryGeometry

#check largerNorthPoint
#print axioms largerNorthPoint

#check largerNorthPoint_mem_circuit
#print axioms largerNorthPoint_mem_circuit

#check crossDomain_sum_zmod_eq_sum_fin
#print axioms crossDomain_sum_zmod_eq_sum_fin

#check outerSeed_not_boundary
#print axioms outerSeed_not_boundary

#check outerSeed_inside
#print axioms outerSeed_inside

#check largerNorthPoint_not_outerInterior
#print axioms largerNorthPoint_not_outerInterior

#check largerSeed_inside
#print axioms largerSeed_inside

#check nestingHeight
#print axioms nestingHeight

#check outerCircuit_nestingHeight
#print axioms outerCircuit_nestingHeight

#check largerCircuit_nestingHeight
#print axioms largerCircuit_nestingHeight

#check outer_larger_pathTrace_disjoint
#print axioms outer_larger_pathTrace_disjoint

#check outerInterior_subset_largerInterior
#print axioms outerInterior_subset_largerInterior

#check outer_inside_larger
#print axioms outer_inside_larger

#check larger_marks_exterior_to_outer
#print axioms larger_marks_exterior_to_outer

#check larger_cross_exterior_to_outer
#print axioms larger_cross_exterior_to_outer

#check larger_empty_support_exterior_to_outer
#print axioms larger_empty_support_exterior_to_outer

#check largerCircuit_ne_outerCircuit
#print axioms largerCircuit_ne_outerCircuit

#check chargedSquare
#print axioms chargedSquare

#check chargedSquare_observationEdge
#print axioms chargedSquare_observationEdge

#check chargedSquare_inside
#print axioms chargedSquare_inside

#check clientA
#print axioms clientA

#check clientA_decreasing
#print axioms clientA_decreasing

#check clientA_interior
#print axioms clientA_interior

#check finiteState_mem_clientA
#print axioms finiteState_mem_clientA

#check finiteSpin_of_mem_larger
#print axioms finiteSpin_of_mem_larger

#check finiteState_largerCircuit
#print axioms finiteState_largerCircuit

#check finiteState_open_larger
#print axioms finiteState_open_larger

#check finiteState_mem_largerPositiveBoundary
#print axioms finiteState_mem_largerPositiveBoundary

#check finiteState_mem_largerOpenBoundary
#print axioms finiteState_mem_largerOpenBoundary

#check finiteState_mem_largerOpenBoundary_empty
#print axioms finiteState_mem_largerOpenBoundary_empty

#check outerReveal
#print axioms outerReveal

#check finiteState_mem_outerOpenBoundary
#print axioms finiteState_mem_outerOpenBoundary

#check clientP
#print axioms clientP

#check clientU
#print axioms clientU

#check clientF
#print axioms clientF

#check finiteState_mem_clientP
#print axioms finiteState_mem_clientP

#check finiteState_mem_clientU
#print axioms finiteState_mem_clientU

#check finiteState_mem_clientF
#print axioms finiteState_mem_clientF

#check finiteState_mem_base_conditioning
#print axioms finiteState_mem_base_conditioning

#check finiteState_mem_retained_conditioning
#print axioms finiteState_mem_retained_conditioning

#check finiteState_pos_of_mem
#print axioms finiteState_pos_of_mem

#check client_base_conditioning_pos
#print axioms client_base_conditioning_pos

#check client_retained_conditioning_pos
#print axioms client_retained_conditioning_pos

#check clientP_pos
#print axioms clientP_pos

#check client_exterior_univ
#print axioms client_exterior_univ

#check charged_twoDomain_comparison
#print axioms charged_twoDomain_comparison
