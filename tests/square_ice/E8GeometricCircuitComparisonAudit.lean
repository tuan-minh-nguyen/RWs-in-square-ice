import SquareIce.TorusLimit.E8GeometricCircuitComparison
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

#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.insideSquare_of_inside_evenEndpoint
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.interiorObservationCircuitSupport_iff_inside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_one_negativeCircuitPreimage_inter_eq
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.positiveBoundaryPreimage_eq_circuitReveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CircuitBoundaryGeometry.isHomogeneousOpenReveal
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.positiveBoundaryPreimage_eq_e8OpenBoundaryEvent
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_negativeCircuit_eq_e8
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_negativeCircuit_comparison
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.negativeCircuitPreimage_subset_partialNegativeCircuitPreimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.exists_partialNegativeCircuit_blocking
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_partialNegativeCircuit_comparison
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_partialNegativeCircuit_exterior_conditional
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_positiveBoundary_negativeCircuit_mul_le
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.zeroWindingPMF_geometricCircuit_comparison

audit_module_axioms SquareIce.TorusLimit.E8GeometricCircuitComparison
