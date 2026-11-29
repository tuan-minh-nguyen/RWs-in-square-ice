import SquareIce.TorusLimit.HomogeneousCircuitMarkov
import Lean

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.BoundaryHeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.BoundaryHeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.level_at_minus
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.level_at_minus
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.polarAlign_eq_translate
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.polarAlign_eq_translate
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.polarAlign_boundary_of_homogeneous
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.polarAlign_boundary_of_homogeneous
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.evenSpin_polarAlign_of_homogeneous
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.evenSpin_polarAlign_of_homogeneous
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.oneLipschitz_polarSpliceHeight_of_homogeneous
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.oneLipschitz_polarSpliceHeight_of_homogeneous
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryHeight_polarSpliceHeight
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryHeight_polarSpliceHeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.splice
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.splice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.twoGaugeHeight_splice
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.twoGaugeHeight_splice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.evenSpin_splice_inside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.evenSpin_splice_inside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.Boundary
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.Boundary
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.spliceState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.spliceState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.mem_spliceState_edges
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.mem_spliceState_edges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.twoGaugeHeight_spliceState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.twoGaugeHeight_spliceState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundary_spliceState
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundary_spliceState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingSquareWeight_splice_inside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingSquareWeight_splice_inside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingSquareWeight_splice_outside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingSquareWeight_splice_outside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.stateWeight_mul_splice
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.stateWeight_mul_splice
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.exchange
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.exchange
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.interiorEvent_spliceState_mem_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.interiorEvent_spliceState_mem_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.exteriorEvent_spliceState_mem_iff
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.exteriorEvent_spliceState_mem_iff
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryFintype
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryFintype
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_markov
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_markov
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_conditional
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_conditional
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryHeight_of_positiveSignedPath
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.boundaryHeight_of_positiveSignedPath
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.Boundary.of_agree_outside
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.Boundary.of_agree_outside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_conditional_fibre
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.zeroWindingPMF_conditional_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.e8PMF_conditional_bothZero
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.Homogeneous.e8PMF_conditional_bothZero

open Lean Elab Command

/-- Elaborate an individual full-@ check and axiom report for every constant
whose canonical source module is exactly `HomogeneousCircuitMarkov`. This
includes private declarations and compiler-generated structure fields. -/
elab "#audit_homogeneous_circuit_markov_module" : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? `SquareIce.TorusLimit.HomogeneousCircuitMarkov
    | throwError "Module HomogeneousCircuitMarkov is not imported"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module HomogeneousCircuitMarkov contains no declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    if (name.toString.splitOn "_closed_").length = 1 then
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do
        throwError "{name} depends on forbidden axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in HomogeneousCircuitMarkov"

#audit_homogeneous_circuit_markov_module
