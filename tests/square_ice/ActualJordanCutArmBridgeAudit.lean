import SquareIce.Components.ActualJordanCutArmBridge

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Audit every declaration attributed to the candidate module. The exact
inventory includes generated and canonical-private declarations if present;
each receives an independent recursive axiom guard and literal `#print axioms`. -/
elab "audit_o1_jordan_cut_arm " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "Module has no declarations: {mod.getId}"
  let privatePrefix := "_private.SquareIce.Components.ActualJordanCutArmBridge."
  let privateDeclarations := declarations.filter fun name =>
    name.toString.startsWith privatePrefix
  let publicDeclarations := declarations.filter fun name =>
    !name.toString.startsWith "_private."
  let expectedPublic : Array String := #[
    "SquareIce.actualJordanCutArmK",
    "SquareIce.actualJordanCutArmK.eq_1",
    "SquareIce.actualJordanCutArmK_eq_zero_iff",
    "SquareIce.actualRadiusCircuitInterface_of_jordanCutArmK_eq",
    "SquareIce.actualTwoOrientation_compl_subset_jordanCutArm_failure",
    "SquareIce.actualTwoOrientation_compl_subset_jordanCutArm_failure._proof_1_1",
    "SquareIce.componentRadiusTop_tail_of_jordanCutArmTails",
    "SquareIce.measure_twoOrientation_compl_le_of_jordanCutArmTails"]
  let actualPublic := publicDeclarations.map fun name => name.toString
  unless actualPublic == expectedPublic do
    throwError "Unexpected public/generated inventory: {actualPublic}"
  let actualPrivate := privateDeclarations.map fun name => name.toString
  unless actualPrivate == #[] do
    throwError "Unexpected canonical-private inventory: {actualPrivate}"
  unless publicDeclarations.size + privateDeclarations.size == declarations.size do
    throwError "Uncategorized declaration in {mod.getId}"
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

audit_o1_jordan_cut_arm SquareIce.Components.ActualJordanCutArmBridge
