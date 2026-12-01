import SquareIce.TorusLimit.CommonLawNativeRealizationClient

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/- Pin the old primitives consumed by the new common-law construction. -/
#check @SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
#check @SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR.coherentE3Input_of_all_native_flips
#check @SquareIce.TorusLimit.ae_allPlanarComponents_bounded_of_two_mul_circuit_tail
#check @SquareIce.TorusLimit.ae_allOddFacesFinite_of_crossingArmTails
#check @SquareIce.actualRadiusCircuitInterface_of_jordanCutArmK_eq
#check @SquareIce.TorusLimit.CommonLimit.Bridge.commonLimitCertificate
#check @SquareIce.TorusLimit.CommonTorusLimitReversible.CommonLimitCertificate.log_heightVariance_on_stoppedWalkRadius
#check @SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance.integral_originalCrossMoment_eq_unsignedCrossKernel
#check @SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw.integral_markedSignEvent_eq_fair

/- Audit every declaration attributed to each new canonical-relative module,
including generated and canonical-private names. -/
elab "audit_o1_native_realization " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private." ++ mod.getId.toString ++ "."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  let targetModule := `SquareIce.TorusLimit.CommonLawNativeRealization
  if mod.getId == targetModule && privateDeclarations.isEmpty then
    throwError "No canonical-private declarations found in {mod.getId}"
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
  let expectedPublic : Array String :=
    if mod.getId == targetModule then #[
      "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.commonLimit_nativeRealization_of_actualJordanCutArmTails"]
    else #[
      "SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.Client.commonLimit_nativeRealization_heightVariance_planar_and_conditional_markedSignProbability"]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String :=
    if mod.getId == targetModule then #[
      "_private.SquareIce.TorusLimit.CommonLawNativeRealization.0.SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization.noJordanCircuit_tail_of_actualJordanCutArmTails"]
    else #[]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  for name in publicDeclarations do
    logInfo m!"O1_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"O1_PRIVATE {name}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"O1_SIGNATURE @{declaration} : {info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
    logInfo m!"O1_AXIOM_GUARD @{declaration}: {axioms.toList}"
  logInfo m!"O1_DISCOVERY_COUNTS total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"

audit_o1_native_realization SquareIce.TorusLimit.CommonLawNativeRealization
audit_o1_native_realization SquareIce.TorusLimit.CommonLawNativeRealizationClient
