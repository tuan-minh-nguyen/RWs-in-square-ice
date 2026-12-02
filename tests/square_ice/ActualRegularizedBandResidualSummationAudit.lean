import SquareIce.Probability.ActualRegularizedBandResidualSummation
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

#print SquareIce.InfiniteVolume.StationaryModel.norm_increment_toLp_two_le_four
#print SquareIce.InfiniteVolume.StationaryModel.norm_streamForcing_le_bandAxisL2
#print SquareIce.InfiniteVolume.StationaryModel.bandAxisL2_le_axisWeight_mul_bandFaceL4
#print SquareIce.InfiniteVolume.StationaryModel.norm_streamForcing_le_axisWeight_mul_bandFaceL4
#print SquareIce.InfiniteVolume.StationaryModel.actualBandResidualCurrent_regularized_summableSlice

open Lean Elab Command

/-- Inventory and audit every declaration attributed to the new module.  The
full non-exporting environment exposes canonical private and generated entries;
each available declaration gets a full-signature print and collectAxioms check.
-/
elab "audit_regularized_band_residual_summation " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index && fullEnv.constants.contains name then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let isPrivate := fun (name : Name) => name.toString.startsWith "_private."
  let publics := declarations.filter fun name => !isPrivate name
  let privates := declarations.filter isPrivate
  if publics.isEmpty then throwError "No public/generated declarations in {mod.getId}"
  logInfo m!"MODULE {mod.getId}: {publics.size} public/generated and {privates.size} canonical-private declarations"
  let expected : Array Name := #[
    `SquareIce.InfiniteVolume.StationaryModel.norm_increment_toLp_two_le_four,
    `SquareIce.InfiniteVolume.StationaryModel.norm_streamForcing_le_bandAxisL2,
    `SquareIce.InfiniteVolume.StationaryModel.bandAxisL2_le_axisWeight_mul_bandFaceL4,
    `SquareIce.InfiniteVolume.StationaryModel.norm_streamForcing_le_axisWeight_mul_bandFaceL4,
    `SquareIce.InfiniteVolume.StationaryModel.actualBandResidualCurrent_regularized_summableSlice
  ]
  unless expected.all declarations.contains do
    throwError "A required new theorem is absent from the module inventory"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let kind := if isPrivate declaration then "CANONICAL_PRIVATE" else "PUBLIC_OR_GENERATED"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from the non-exporting environment: {declaration}"
    logInfo m!"{kind} FULL-@ SIGNATURE @{declaration} : {info.type}"
    match info with
    | .defnInfo value => logInfo m!"DYNAMIC_PRINT_VALUE @{declaration}: {value.value}"
    | .thmInfo value => logInfo m!"DYNAMIC_PRINT_PROOF @{declaration}: {value.value}"
    | .axiomInfo _ => throwError "Unexpected axiom declaration in new module: {declaration}"
    | _ => pure ()
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    logInfo m!"PRINT_AXIOMS @{declaration}: {axioms.toList}"
  logInfo m!"AUDIT_MODULE_OK module={mod.getId} declarations={declarations.size} publicGenerated={publics.size} private={privates.size}"

audit_regularized_band_residual_summation SquareIce.Probability.ActualRegularizedBandResidualSummation
