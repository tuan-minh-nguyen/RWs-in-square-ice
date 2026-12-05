import SquareIce.Probability.RaySpinkaProtectedHistoryTranslation
import Lean.Util.CollectAxioms
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-- Complete compiler-attributed signature and recursive-axiom audit for this
production module, including public, generated and canonical-private names.
If metadata has no ConstantInfo, the name and the actual collectAxioms result
are printed explicitly rather than silently omitted or given a fake signature. -/
elab "audit_protected_history_translation " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut missing : Nat := 0
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"SIGNATURE @{declaration} : {info.type}"
    else
      missing := missing + 1
      logInfo m!"METADATA_ONLY_NO_CONSTANTINFO @{declaration}"
    let closure ← collectAxioms declaration
    unless closure.all allowed.contains do
      throwError "FORBIDDEN AXIOMS @{declaration}: {closure.toList}"
    if closure.isEmpty then
      logInfo m!"AXIOMS @{declaration} : []"
    else
      logInfo m!"AXIOMS @{declaration} : {closure.toList}"
  logInfo m!"AUDITED_MODULE @{mod.getId} DECLARATIONS={declarations.size} METADATA_ONLY={missing}"

audit_protected_history_translation SquareIce.Probability.RaySpinkaProtectedHistoryTranslation
