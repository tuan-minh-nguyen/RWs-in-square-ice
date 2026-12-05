import SquareIce.Probability.RaySpinkaActualInitialMarginalClient
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

/-- Recursively audit every declaration attributed by the compiler to a named
module, including private and generated declarations. -/
elab "audit_o1_module " mod:ident : command => do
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
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "FORBIDDEN AXIOMS @{declaration}: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"AXIOMS @{declaration} : []"
    else
      logInfo m!"AXIOMS @{declaration} : {axioms.toList}"
  logInfo m!"AUDITED_MODULE @{mod.getId} DECLARATIONS={declarations.size}"

audit_o1_module SquareIce.Probability.RaySpinkaSourceProcessFinalLaw
audit_o1_module SquareIce.Probability.RaySpinkaSourceScaleChoice
audit_o1_module SquareIce.Probability.RaySpinkaActualFiniteHistoryLaw
audit_o1_module SquareIce.Probability.RaySpinkaActualInitialDomains
audit_o1_module SquareIce.Probability.RaySpinkaIndependentFiniteHistory
audit_o1_module SquareIce.Probability.RaySpinkaActualInitialMarginalClient
