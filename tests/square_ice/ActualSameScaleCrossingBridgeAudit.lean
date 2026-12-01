import SquareIce.Components.ActualSameScaleCrossingBridgeClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/- Discover the complete module-index inventories, including generated and
canonical-private declarations. Index entries without ConstantInfo are reported
separately and are never described as axiom-free. Every available declaration
receives an individual full-@ signature check and #print axioms command. -/
elab "audit_same_scale_crossing " mod:ident : command => do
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
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
  let targetModule := `SquareIce.Components.ActualSameScaleCrossingBridge
  let clientModule := `SquareIce.Components.ActualSameScaleCrossingBridgeClient
  let expectedPublic : Array String :=
    if mod.getId == targetModule then #[
      "SquareIce.TorusLimit.actualSameScaleCrossingInterface_of_ordered_paths",
      "SquareIce.TorusLimit.isActiveAt_iff_rootedActive",
      "SquareIce.TorusLimit.sourceSameScaleCount_eq_card_component_image",
      "SquareIce.TorusLimit.sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings",
      "SquareIce.TorusLimit.sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ"]
    else if mod.getId == clientModule then #[
      "SquareIce.TorusLimit.actualSaturatedBandData_sourceSameScaleCount_eq_card_component_image"]
    else #[]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String := #[]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  let requiredPublic : Array Name :=
    if mod.getId == targetModule then #[
      `SquareIce.TorusLimit.isActiveAt_iff_rootedActive,
      `SquareIce.TorusLimit.sourceSameScaleCount_eq_card_component_image,
      `SquareIce.TorusLimit.sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings,
      `SquareIce.TorusLimit.sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ,
      `SquareIce.TorusLimit.actualSameScaleCrossingInterface_of_ordered_paths]
    else #[
      `SquareIce.TorusLimit.actualSaturatedBandData_sourceSameScaleCount_eq_card_component_image]
  for declaration in requiredPublic do
    unless publicDeclarations.contains declaration do
      throwError "Missing required public declaration {declaration}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"INVENTORY_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"INVENTORY_PRIVATE {name}"
  for declaration in declarations do
    match fullEnv.find? declaration with
    | none =>
        indexOnly := indexOnly.push declaration
        logInfo m!"COMPILER_INDEX_ONLY @{declaration}: no axiom-free claim"
    | some info =>
        let kind := if declaration.toString.startsWith "_private." then
          "AUDITED_PRIVATE" else "AUDITED_PUBLIC"
        logInfo m!"{kind} @{declaration} : {info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← collectAxioms declaration
        unless axioms.all allowed.contains do
          throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
        logInfo m!"{kind}_AXIOMS @{declaration}: {axioms.toList}"
  unless indexOnly.isEmpty do
    throwError "Unexpected compiler-index-only entries: {indexOnly}"
  logInfo m!"AUDIT_COUNTS module={mod.getId} declarations={declarations.size} public={publicDeclarations.size} requiredPublic={requiredPublic.size} private={privateDeclarations.size} compilerIndexOnly={indexOnly.size}"

audit_same_scale_crossing SquareIce.Components.ActualSameScaleCrossingBridge
audit_same_scale_crossing SquareIce.Components.ActualSameScaleCrossingBridgeClient
