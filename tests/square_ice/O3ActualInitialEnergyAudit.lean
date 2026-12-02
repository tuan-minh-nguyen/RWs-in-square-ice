import SquareIce.Components.O3ActualInitialEnergy
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true

/-- Audit every declaration attributed to the new module, including generated
and canonical-private declarations. -/
elab "audit_actual_initial_energy " mod:ident : command => do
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
  let expectedPublic : Array String := #[
    "SquareIce.ComponentBandBridge.O3ActualInitialEnergy.exists_integral_cumulativeNativeCoarseResponse_sub_le",
    "SquareIce.ComponentBandBridge.O3ActualInitialEnergy.exists_integral_cumulativeNativeCoarseResponse_sub_le._simp_1_1",
    "SquareIce.ComponentBandBridge.O3ActualInitialEnergy.integral_cumulativeNativeCoarseResponse_sub_eq_good_add_bad",
    "SquareIce.InfiniteVolume.StationaryCellTrial.FiniteRangeMap.pair.eq_1"]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let expectedPrivate : Array String := #[
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.integrable_interval_mul_coarse",
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.intervalValueMap",
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.intervalValueMap._proof_1",
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.intervalValueMap._proof_2",
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.intervalValueMap._proof_3",
    "_private.SquareIce.Components.O3ActualInitialEnergy.0.SquareIce.ComponentBandBridge.O3ActualInitialEnergy.intervalValueMap.eq_1"]
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == expectedPrivate do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"INVENTORY_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"INVENTORY_PRIVATE {name}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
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
  logInfo m!"AUDIT_COUNTS module={mod.getId} declarations={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size} compilerIndexOnly={indexOnly.size}"

audit_actual_initial_energy SquareIce.Components.O3ActualInitialEnergy
