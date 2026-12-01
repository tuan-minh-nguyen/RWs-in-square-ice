import SquareIce.Analysis.O2ActualQLowEight
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_actual_qlow8_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let publics := declarations.filter fun name => !name.toString.startsWith "_private."
  let privates := declarations.filter fun name => name.toString.startsWith "_private."
  if publics.isEmpty then throwError "No public/generated declarations in {mod.getId}"
  logInfo m!"MODULE {mod.getId}: {publics.size} public/generated and {privates.size} canonical-private declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let kind := if declaration.toString.startsWith "_private." then "CANONICAL_PRIVATE" else "PUBLIC_OR_GENERATED"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"{kind} @{declaration} : {info.type}"
    else if declaration.toString.startsWith "_private." &&
        !declaration.toString.contains ".match_" &&
        !declaration.toString.contains "._redArg" then
      throwError "Authored canonical-private declaration not discoverable with exporting disabled: {declaration}"
    else if let some info := env.find? declaration then
      logInfo m!"INTERNAL_GENERATED @{declaration} : {info.type}"
    else
      logInfo m!"MODULE_INDEX_ONLY @{declaration}: generated compiler entry has no ConstantInfo; no axiom check applicable"
    if (env.find? declaration).isSome then
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
      if axioms.isEmpty then
        logInfo m!"AXIOMS @{declaration}: []"
      else
        logInfo m!"AXIOMS @{declaration}: {axioms.toList} (permitted)"
  logInfo m!"MODULE_COMPLETE {mod.getId}: processed {declarations.size} module-index entries individually"

audit_o2_actual_qlow8_module SquareIce.Analysis.O2ActualQLowEight

#print axioms SquareIce.Analysis.O2ActualQLowEight.lintegral_iSup_qfbCurrentOccupation_add_pow_eight_le
#print axioms SquareIce.Analysis.O2ActualQLowEight.massivePhaseScalar_occupation_eighth_moment_le_of_horizon
#print axioms SquareIce.Analysis.O2ActualQLowEight.exists_massiveDirichletPhase_occupation_eighth_moment_le_of_horizon
#print axioms SquareIce.Analysis.O2ActualQLowEight.exists_actual_summed_lowFrequency_qlow8
#print axioms SquareIce.Analysis.O2ActualQLowEight.exists_actual_summed_lowFrequency_qlow8_scale
