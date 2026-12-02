import SquareIce.Analysis.B2A2MassZeroPeriodicPhaseActionClient
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option warningAsError true

/- Complete dynamic signature and axiom audit of both new modules, including
private and generated declarations. -/
run_cmd do
  let env ← getEnv
  let targets := #[`SquareIce.Analysis.B2A2MassZeroPeriodicPhaseAction,
    `SquareIce.Analysis.B2A2MassZeroPeriodicPhaseActionClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "new module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "no declarations attributed to {target}"
    for declaration in declarations do
      match (env.setExporting false).find? declaration with
      | some info => logInfo m!"FULL_SIGNATURE @{declaration} : {info.type}"
      | none => logInfo m!"COMPILER_ARTIFACT_NO_CONSTANT_INFO @{declaration}"
      let axioms ← Lean.collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {declaration}: {axioms.toList}"
      logInfo m!"COLLECT_AXIOMS {declaration}: {axioms.toList}"
      total := total + 1
    logInfo m!"MODULE_AUDIT_COUNT {target}: {declarations.size}"
  logInfo m!"TOTAL_NEW_DECLARATIONS_AUDITED: {total}"

#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.adjoint_massZeroPhaseMultiplier
#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.norm_massZeroPhaseMultiplier_le_one
#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.massZeroPhaseMultiplier_southwest_augmentedLatticeCutoff
#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.massZeroSouthwestPhaseRow_modeOperator
#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.norm_massZeroNorthPhaseRow_le
#print axioms SquareIce.MassiveMultiplier.MassZeroPeriodicPhaseAction.Client.twoTorus_massZeroPhaseMultiplier_phaseObservable_norm_le
