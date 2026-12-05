import SquareIce.Probability.RaySpinkaRetainedHistorySecondOutsideIn
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-- Complete compiler-attributed signature and recursive axiom inventory for
all declarations of the new production module, including private/generated
constants. -/
elab "audit_second_search_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"SIGNATURE @{declaration} : {info.type}"
    else
      logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO @{declaration}"
    let closure ← collectAxioms declaration
    unless closure.all allowed.contains do
      throwError "FORBIDDEN AXIOMS @{declaration}: {closure.toList}"
    if closure.isEmpty then
      logInfo m!"AXIOMS @{declaration} : []"
    else
      logInfo m!"AXIOMS @{declaration} : {closure.toList}"
  logInfo m!"AUDITED_MODULE @{mod.getId} DECLARATIONS={declarations.size}"

audit_second_search_module SquareIce.Probability.RaySpinkaRetainedHistorySecondOutsideIn
