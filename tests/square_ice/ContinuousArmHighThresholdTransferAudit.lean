import SquareIce.Components.ContinuousArmHighThresholdTransfer
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

run_cmd do
  let env ← getEnv
  let targets := #[
    `SquareIce.Components.ActualContinuousArmStatistics,
    `SquareIce.Components.ActualContinuousCircuitDefect,
    `SquareIce.Components.ContinuousArmSignTransfer,
    `SquareIce.Components.ContinuousArmSourceProbability,
    `SquareIce.Components.ContinuousArmHighThresholdTransfer]
  let required := #[
    `SquareIce.two_le_threshold_continuousSignedK_iff,
    `SquareIce.actualContinuousK_two_le_threshold_iff_source,
    `SquareIce.actualContinuousK_two_le_threshold_iff_source_union,
    `SquareIce.measure_actualContinuousK_two_le_eq_source_orientation,
    `SquareIce.measure_actualContinuousK_two_le_eq_source_union,
    `SquareIce.measure_actualContinuousK_two_le_quadratic_tail_of_orientation]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "Missing module {target}"
    let names := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
    for name in names do
      seen := seen.insert name
      match (env.setExporting false).find? name with
      | some info =>
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "Forbidden axioms for {name}: {axioms.toList}"
        logInfo m!"O1_SIGNATURE {name} : {info.type}"
        logInfo m!"O1_AXIOMS {name}: {axioms.toList}"
      | none =>
        logInfo m!"O1_COMPILER_METADATA {name}"
    logInfo m!"O1_MODULE {target}: audited {names.size} declarations"
  for name in required do
    unless seen.contains name do
      throwError "Missing expected declaration {name}"
  logInfo m!"O1_AUDIT_OK modules={targets.size} new-required={required.size}"
