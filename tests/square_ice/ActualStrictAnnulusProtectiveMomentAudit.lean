import SquareIce.Components.ActualStrictAnnulusProtectiveMomentClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-! Dynamically enumerate each candidate module.  Every declaration with
full-environment information receives an explicit full-`@` signature check,
a `#print axioms` report, and an independent `collectAxioms` allow-list check. -/
elab "audit_d8_module " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "Candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  let declarations := indexed.filter fun name => fullEnv.constants.contains name
  let indexOnly := indexed.filter fun name => !fullEnv.constants.contains name
  if declarations.isEmpty then
    throwError "Candidate module has no declarations: {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  for name in indexOnly do
    logInfo m!"D8_AUDIT_INDEX_ONLY|{module}|{name}"
  for declaration in declarations do
    let isPrivate := declaration.toString.startsWith "_private."
    if isPrivate && !declaration.toString.startsWith privatePrefix then
      throwError "Noncanonical private declaration in {module}: {declaration}"
    let visibility := if isPrivate then "private" else "publicGenerated"
    let some info := fullEnv.find? declaration
      | throwError "Declaration hidden from full environment: {declaration}"
    logInfo m!"D8_AUDIT_BEGIN|{module}|{visibility}|{declaration}"
    logInfo m!"D8_AUDIT_SIGNATURE|{module}|{visibility}|{declaration}|{info.type}"
    let stx := mkIdent declaration
    elabCommand (← `(command| #check @$stx))
    elabCommand (← `(command| #print axioms $stx))
    let axioms ← collectAxioms declaration
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {declaration}: {axioms.toList}"
    logInfo m!"D8_AUDIT_AXIOMS|{module}|{visibility}|{declaration}|{axioms.toList}"
  let privateDeclarations := declarations.filter fun name => name.toString.startsWith "_private."
  let privateCount := privateDeclarations.size
  logInfo m!"D8_AUDIT_DONE|{module}|total={declarations.size}|publicGenerated={declarations.size - privateCount}|private={privateCount}|indexOnly={indexOnly.size}"

audit_d8_module SquareIce.Components.ActualStrictAnnulusProtectiveMoment
audit_d8_module SquareIce.Components.ActualStrictAnnulusProtectiveMomentClient

-- Explicit pins for every source-level public declaration.
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.RootedShellConstant
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.RootedShellConstant
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measurableSet_rootedShellConstant
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measurableSet_rootedShellConstant
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measure_rootedShellConstant_compl_le_of_strictJordanCutArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measure_rootedShellConstant_compl_le_of_strictJordanCutArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measureReal_rootedShellConstant_compl_le_of_strictJordanCutArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.measureReal_rootedShellConstant_compl_le_of_strictJordanCutArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails_rpow
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails_rpow
#check @SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_twoFace_normalizedIncrementBetween_sq_le_one_half
#print axioms SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit.integral_twoFace_normalizedIncrementBetween_sq_le_one_half
