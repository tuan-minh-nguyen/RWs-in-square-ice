import SquareIce.TorusLimit.DualBoundaryCycleClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-- Check both modules' complete public/generated inventories and independently
collect axioms, including declarations hidden from the ordinary exporting view. -/
elab "audit_dual_boundary " mod:ident " count=" expected:num : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  unless declarations.size == expected.getNat do
    throwError "Unexpected declaration count in {mod.getId}: {declarations.size}, expected {expected.getNat}"
  let privatePrefix := "_private." ++ mod.getId.toString ++ "."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
  let fullEnv := env.setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut indexOnly : Array Name := #[]
  for name in publicDeclarations do
    logInfo m!"DUAL_BOUNDARY_PUBLIC {name}"
  for name in privateDeclarations do
    logInfo m!"DUAL_BOUNDARY_PRIVATE {name}"
  for declaration in declarations do
    if declaration.toString.startsWith "_private." &&
        !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration name: {declaration}"
    match fullEnv.find? declaration with
    | none =>
        indexOnly := indexOnly.push declaration
        logInfo m!"DUAL_BOUNDARY_INDEX_ONLY @{declaration}: no axiom-free claim"
    | some info =>
        logInfo m!"DUAL_BOUNDARY_SIGNATURE @{declaration} : {info.type}"
        let stx := mkIdent declaration
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        let axioms ← collectAxioms declaration
        unless axioms.all allowed.contains do
          throwError "{declaration} depends on disallowed axioms: {axioms.toList}"
        logInfo m!"DUAL_BOUNDARY_AXIOMS @{declaration}: {axioms.toList}"
  unless indexOnly.isEmpty do
    throwError "Unexpected compiler-index-only entries: {indexOnly}"
  logInfo m!"DUAL_BOUNDARY_COUNT module={mod.getId} declarations={declarations.size} public={publicDeclarations.size} private={privateDeclarations.size} compilerIndexOnly={indexOnly.size}"

audit_dual_boundary SquareIce.TorusLimit.DualBoundaryCycle count=183
audit_dual_boundary SquareIce.TorusLimit.DualBoundaryCycleClient count=18
