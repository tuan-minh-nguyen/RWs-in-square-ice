import SquareIce.TorusLimit.CommonLimitChangingCellStatisticsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom inventory for the new
common changing-cell modules. Public, generated, canonical-private and
metadata-only entries are retained. Every available declaration receives a
full `@` signature and both kernel-printed and collected axiom reports. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_common_changing_cell " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {module}"
  let expectedCore : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics.commonLimit_fairAligned_changingCell_statistics]
  let expectedClient : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics.Client.zeroCutoff_twoByTwo_unitMass_e0_client]
  let expected := if module == `SquareIce.TorusLimit.CommonLimitChangingCellStatistics
    then expectedCore else expectedClient
  unless expected.all indexed.contains do
    throwError "a required changing-cell declaration is missing from {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut artifactAxiomFailures : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"COMMON-CHANGING-CELL-SIGNATURE|{module}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"COMMON-CHANGING-CELL-METADATA-ONLY-NO-CONSTANT-INFO|{module}|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
      artifactAxiomFailures := artifactAxiomFailures + 1
      pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
    logInfo m!"COMMON-CHANGING-CELL-COLLECT-AXIOMS|{module}|{visibility}|{name}|{axiomReport}"
  logInfo m!"COMMON-CHANGING-CELL-AUDIT-OK|{module}"
  logInfo m!"COMMON-CHANGING-CELL-AUDIT-COUNTS|{module}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInformationUnavailable={artifactAxiomFailures}"

audit_common_changing_cell SquareIce.TorusLimit.CommonLimitChangingCellStatistics
audit_common_changing_cell SquareIce.TorusLimit.CommonLimitChangingCellStatisticsClient
