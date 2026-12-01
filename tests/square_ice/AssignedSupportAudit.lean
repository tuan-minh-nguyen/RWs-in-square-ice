import SquareIce.Components.ActualProtectiveCircuitOrientation
import SquareIce.Components.ActualCrossingArmIncrementTail
import SquareIce.Probability.ActualCutArmDyadic
import SquareIce.Probability.ActualCutArmAngularObstruction

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Fresh module-indexed coverage of the assigned supporting declarations.
Compiler-generated and canonical-private declarations are retained, not only
source-level theorem names. Every declaration receives a recursive axiom guard. -/
elab "audit_o1_assigned_support" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `SquareIce.Components.ActualPositiveCircuitRadius,
    `SquareIce.Components.ActualProtectiveCircuitOrientation,
    `SquareIce.Components.ComponentNormalizedProtectiveTail,
    `SquareIce.Components.ActualCrossingArmIncrementTail,
    `SquareIce.Probability.ActualCutArmNonvacuous,
    `SquareIce.Probability.ActualCutArmDyadic,
    `SquareIce.Probability.ActualCutArmAngularObstruction]
  for mod in modules do
    let some index := env.getModuleIdx? mod
      | throwError "Support module not imported: {mod}"
    let indexedDeclarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
    let declarations := indexedDeclarations.filter fun name => env.contains name
    let indexOnly := indexedDeclarations.filter fun name => !env.contains name
    for name in indexOnly do
      logInfo m!"O1_SUPPORT_INDEX_ONLY {mod} {name}"
    if declarations.isEmpty then
      throwError "No declarations attributed to {mod}"
    let privatePrefix := "_private." ++ mod.toString ++ "."
    let privateDeclarations := declarations.filter fun name =>
      name.toString.startsWith privatePrefix
    let publicDeclarations := declarations.filter fun name =>
      !name.toString.startsWith "_private."
    unless publicDeclarations.size + privateDeclarations.size == declarations.size do
      throwError "Uncategorized declaration in {mod}"
    for declaration in declarations do
      if declaration.toString.startsWith "_private." &&
          !declaration.toString.startsWith privatePrefix then
        throwError "Noncanonical private declaration name: {declaration}"
    for name in publicDeclarations do
      logInfo m!"O1_SUPPORT_PUBLIC {mod} {name}"
    for name in privateDeclarations do
      logInfo m!"O1_SUPPORT_PRIVATE {mod} {name}"
    for declaration in declarations do
      let some info := env.find? declaration
        | throwError "Declaration hidden from environment: {declaration}"
      logInfo m!"O1_SUPPORT_SIGNATURE @{declaration} : {info.type}"
      let stx := mkIdent declaration
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
      logInfo m!"O1_SUPPORT_AXIOM_GUARD @{declaration}: {axioms.toList}"
    logInfo m!"O1_SUPPORT_INDEX_COUNTS module={mod} indexOnly={indexOnly.size}"
    logInfo m!"O1_SUPPORT_COUNTS module={mod} total={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size}"

audit_o1_assigned_support
