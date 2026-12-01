import SquareIce.Analysis.O2ActualJointOccupation
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_m2_joint_module " mod:ident : command => do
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

audit_m2_joint_module SquareIce.Analysis.O2ActualPhaseCurrent
audit_m2_joint_module SquareIce.Analysis.O2ActualScalarOccupation
audit_m2_joint_module SquareIce.Analysis.O2ActualJointOccupation

#print axioms SquareIce.Analysis.O2ActualPhaseCurrent.potentialRep
#print axioms SquareIce.Analysis.O2ActualPhaseCurrent.phaseDirichletRep
#print axioms SquareIce.Analysis.O2ActualPhaseCurrent.phaseCurrentBudget
#print axioms SquareIce.Analysis.O2ActualScalarOccupation.phaseScalarRep
#print axioms SquareIce.Analysis.O2ActualScalarOccupation.massivePhaseScalar
#print axioms SquareIce.Analysis.O2ActualJointOccupation.massiveDirichletPhaseRep
#print axioms SquareIce.Analysis.O2ActualJointOccupation.massiveDirichletPhaseObservable
#print axioms SquareIce.Analysis.O2ActualJointOccupation.ae_massiveDirichletPhaseRep_eq_real
#print axioms SquareIce.Analysis.O2ActualJointOccupation.exists_massiveDirichletPhase_occupation_eighth_moment_le
#print axioms SquareIce.Analysis.O2ActualJointOccupation.exists_actual_summed_lowFrequency_joint_occupation_bounds
