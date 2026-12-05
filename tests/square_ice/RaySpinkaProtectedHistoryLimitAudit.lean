import SquareIce.Probability.RaySpinkaProtectedHistoryLimit
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-- Complete compiler-attributed signature and recursive-axiom audit for the
production module, including canonical-private and generated declarations. -/
elab "audit_history_limit_module " mod:ident : command => do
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
      throwError "missing constant information: {declaration}"
    let closure ← collectAxioms declaration
    unless closure.all allowed.contains do
      throwError "FORBIDDEN AXIOMS @{declaration}: {closure.toList}"
    if closure.isEmpty then
      logInfo m!"AXIOMS @{declaration} : []"
    else
      logInfo m!"AXIOMS @{declaration} : {closure.toList}"
  logInfo m!"AUDITED_MODULE @{mod.getId} DECLARATIONS={declarations.size}"

audit_history_limit_module SquareIce.Probability.RaySpinkaProtectedHistoryLimit
