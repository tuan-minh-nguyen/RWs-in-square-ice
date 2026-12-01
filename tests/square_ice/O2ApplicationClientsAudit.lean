import SquareIce.Analysis.O2ActualComparisonAssembly
import SquareIce.Analysis.O2ManuscriptMultiplier
import SquareIce.Analysis.O2MaximalMoment
import Lean

/-! Full dynamic declaration audit for the O2 application-client sources. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_application_module_axioms " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"@{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"{declaration} does not depend on any axioms"
    else
      logInfo m!"{declaration} depends on axioms: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_o2_application_module_axioms SquareIce.Analysis.O2ActualComparisonAssembly
audit_o2_application_module_axioms SquareIce.Analysis.O2ManuscriptMultiplier
audit_o2_application_module_axioms SquareIce.Analysis.O2StationaryComparison
audit_o2_application_module_axioms SquareIce.Analysis.O2MaximalMoment
