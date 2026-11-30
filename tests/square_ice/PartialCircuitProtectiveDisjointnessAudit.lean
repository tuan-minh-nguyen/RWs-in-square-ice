import SquareIce.TorusLimit.PartialCircuitProtectiveDisjointness
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.AvoidsPrescribedEdgeEndpoints
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.disjoint_partialNegativeCircuit_uniformlyWindingSeparated
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.residual_eq_protective_union_unprotected
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.windingSeparated_of_observationCircuit_farRight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.uniformlyWindingSeparatedPositivePath_of_farRight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.torusSignedAgreementPath_iff_twoGaugeHeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.measureReal_uniformlySeparated_le_of_protective_mass
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.ProtectiveDisjointness.zeroWindingPMF_uniformlySeparated_le_of_homogeneous_circuit_bound

audit_module_axioms SquareIce.TorusLimit.PartialCircuitProtectiveDisjointness
