import SquareIce.TorusLimit.AdaptiveGeometricConditioning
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

#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.gaugeHeight_includeZeroWinding_eq_twoGaugeHeight
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.torusSpin_eq_of_twoGaugeHeight_eq
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.isPolarExteriorEvent_negativeBoundaryPreimage
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.positiveBoundary_negativeBoundary_conditioning_eq_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.inside_or_crossing_of_prescribedFullyExteriorAnnulusEdges
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.CrossingBoundaryScars.exteriorSupport
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.avoidsPrescribedEdgeEndpoints_exteriorObservationSquares_of_inside
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.badPath_subset_conditioning_of_subset_fibre
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.conditioning_pos_of_squareIce_reference
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.zeroWindingPMF_one_uniformlySeparated_le_of_supported_conditioning
#check @SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry.zeroWindingPMF_one_uniformlySeparated_le_of_fullExterior_conditioning

audit_module_axioms SquareIce.TorusLimit.AdaptiveGeometricConditioning
