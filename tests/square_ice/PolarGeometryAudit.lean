import SquareIce.TorusLimit.PolarGeometry
import Lean

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#check @SquareIce.TorusLimit.DKKLMAuxiliary.ordinaryAdjacent_of_adjacent
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.ordinaryAdjacent_of_adjacent

#check @SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_of_coords
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_of_coords

#check @SquareIce.TorusLimit.DKKLMAuxiliary.agreementCircuitPolygon_vert_mem'
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.agreementCircuitPolygon_vert_mem'

#check @SquareIce.TorusLimit.DKKLMAuxiliary.coords_of_mem_agreementCircuitInterior
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.coords_of_mem_agreementCircuitInterior

#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_circuit_of_adjacent_inside_outside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_circuit_of_adjacent_inside_outside

#check @SquareIce.TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_getElem
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_getElem

#check @SquareIce.TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem

#check @SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_add_of_bounds
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_add_of_bounds

#check @SquareIce.TorusLimit.DKKLMAuxiliary.origin_not_mem_agreementCircuitInterior_of_window
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.origin_not_mem_agreementCircuitInterior_of_window

#check @SquareIce.TorusLimit.DKKLMAuxiliary.adjacent_vertexRep_vertexMod_of_inside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.adjacent_vertexRep_vertexMod_of_inside

#check @SquareIce.TorusLimit.DKKLMAuxiliary.signedCircuitBoundarySign
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.signedCircuitBoundarySign

#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_circuit_of_signedCircuitBoundarySign_ne_none
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_circuit_of_signedCircuitBoundarySign_ne_none

#check @SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_of_mem_window
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_of_mem_window

#check @SquareIce.TorusLimit.DKKLMAuxiliary.polarDomainOfSignedCircuitWindow
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.polarDomainOfSignedCircuitWindow

#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_plus_of_signedCircuitBoundarySign_eq_true
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_plus_of_signedCircuitBoundarySign_eq_true

#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_minus_of_signedCircuitBoundarySign_eq_false
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_minus_of_signedCircuitBoundarySign_eq_false

#check @SquareIce.TorusLimit.DKKLMAuxiliary.polarBoundaryHeight_twoGaugeHeight_signedCircuitWindow
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.polarBoundaryHeight_twoGaugeHeight_signedCircuitWindow

#check @SquareIce.TorusLimit.DKKLMAuxiliary.diagonal_specification
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.diagonal_specification

#check @SquareIce.TorusLimit.DKKLMAuxiliary.crossesCircuit_of_inside_outside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.crossesCircuit_of_inside_outside

#check @SquareIce.TorusLimit.DKKLMAuxiliary.oddDiagonal_coordinate_bounds
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.oddDiagonal_coordinate_bounds

#check @SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_eq_of_inside_of_bounds
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_eq_of_inside_of_bounds

#check @SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_pair_of_diagonal_inside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.vertexRep_vertexMod_pair_of_diagonal_inside

#check @SquareIce.TorusLimit.DKKLMAuxiliary.circuitDiagonal_evenDiagonal_of_crossingSquare
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.circuitDiagonal_evenDiagonal_of_crossingSquare

#check @SquareIce.TorusLimit.DKKLMAuxiliary.mem_of_consecutivePair
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.mem_of_consecutivePair

#check @SquareIce.TorusLimit.DKKLMAuxiliary.polarBoundaryEdges_of_signedCircuitOpens
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.polarBoundaryEdges_of_signedCircuitOpens

open Lean Elab Command

elab "#audit_polar_geometry_module" : command => do
  let env ← getEnv
  for h : idx in *...env.header.moduleData.size do
    let moduleName := env.header.moduleNames[idx]!
    if moduleName == `SquareIce.TorusLimit.PolarGeometry then
      for name in env.header.moduleData[idx].constNames do
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))

#audit_polar_geometry_module
