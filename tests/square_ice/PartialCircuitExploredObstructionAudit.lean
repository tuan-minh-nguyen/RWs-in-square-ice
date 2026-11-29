import SquareIce.TorusLimit.PartialCircuitExploredObstruction
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

#check @SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_congr_of_evenSpin
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_congr_of_evenSpin

#check @SquareIce.TorusLimit.DKKLMPolarExplored.fixedSignedAgreementCircuitEvent
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.fixedSignedAgreementCircuitEvent

#check @SquareIce.TorusLimit.DKKLMPolarExplored.isPolarInteriorEvent_fixedSignedAgreementCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.isPolarInteriorEvent_fixedSignedAgreementCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.isPolarExteriorEvent_fixedSignedAgreementCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.isPolarExteriorEvent_fixedSignedAgreementCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.isPolarExteriorEvent_fixedOpenEdge
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.isPolarExteriorEvent_fixedOpenEdge

#check @SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeWindowCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeWindowCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.oddFace_scarFreeWindowSeed
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.oddFace_scarFreeWindowSeed

#check @SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_scarFreeWindowCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_scarFreeWindowCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementPath_scarFreeWindowCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementPath_scarFreeWindowCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeWindowCircuit_mem_window
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeWindowCircuit_mem_window

#check @SquareIce.TorusLimit.DKKLMPolarExplored.origin_not_mem_scarFreeWindowCircuitInterior
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.origin_not_mem_scarFreeWindowCircuitInterior

#check @SquareIce.TorusLimit.DKKLMPolarExplored.no_negative_subarc_scarFreeWindowCircuit
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.no_negative_subarc_scarFreeWindowCircuit

#check @SquareIce.TorusLimit.DKKLMPolarExplored.twoGaugeHeight_scarFreeSample
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.twoGaugeHeight_scarFreeSample

#check @SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeEnvironmentNonempty
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeEnvironmentNonempty

#check @SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeAuxState
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeAuxState

#check @SquareIce.TorusLimit.DKKLMPolarExplored.twoGaugeHeight_scarFreeAuxState
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.twoGaugeHeight_scarFreeAuxState

#check @SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeAuxState_mem_support
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.scarFreeAuxState_mem_support

#check @SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_scarFreeAuxState
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.signedAgreementCircuit_scarFreeAuxState

#check @SquareIce.TorusLimit.DKKLMPolarExplored.no_scarFree_polarWindow_negative_arc
#print axioms SquareIce.TorusLimit.DKKLMPolarExplored.no_scarFree_polarWindow_negative_arc

elab "audit_m6_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}; only permitted axioms occur"

audit_m6_module_axioms SquareIce.TorusLimit.PartialCircuitExploredObstruction
