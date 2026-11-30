import SquareIce.TorusLimit.E8PlanarConditionalTransport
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

#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.squareIcePlanarState
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.squareIcePlanarState_image_preimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_one_squareIcePlanarState_preimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_one_exteriorFibre_planar_conditional_probability
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_one_exteriorFibre_planar_conditional_preimage_probability
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_exteriorFibre_conditional_of_planar_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_planar_probability
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_fibre_of_planar_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_conditional_of_exterior_fibre_mul_bounds
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_conditional_of_exterior_fibre_ratio_bounds
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_positiveBoundary_negativeCircuit_exterior_conditional
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_single_planar_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_uniform_planar_bound
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_single_planar_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_uniform_planar_bound

#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_one_exteriorFibre_planar_conditional_probability
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.zeroWindingPMF_positiveBoundary_negativeCircuit_exterior_conditional
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_single_planar_fibre
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_single_planar_fibre
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_negativeCircuit_of_uniform_planar_bound
#print axioms SquareIce.TorusLimit.DKKLMAuxiliary.PlanarConditionalTransport.le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_uniform_planar_bound

audit_module_axioms SquareIce.TorusLimit.E8PlanarConditionalTransport
