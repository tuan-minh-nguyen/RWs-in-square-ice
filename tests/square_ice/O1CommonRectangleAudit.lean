import SquareIce.Components.O1CommonRectangleClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Dynamic audit of every compiler-attributed declaration in the repaired
chain and the new client.  Required names guard against an accidentally empty
or misattributed import, but are not the audit's declaration inventory. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.O1PhysicalNesting,
    `SquareIce.TorusLimit.O1PhysicalNestingJordan,
    `SquareIce.TorusLimit.O1PhysicalNestingAlternation,
    `SquareIce.TorusLimit.O1PhysicalBandAssembly,
    `SquareIce.Components.O1CommonRectangle,
    `SquareIce.Components.O1CommonRectangleClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.O1PhysicalNesting,
      `SquareIce.TorusLimit.O1PhysicalNesting.outer_value_at_active),
    (`SquareIce.TorusLimit.O1PhysicalNestingJordan,
      `SquareIce.TorusLimit.O1PhysicalNesting.physicalGeometry_nested),
    (`SquareIce.TorusLimit.O1PhysicalNestingAlternation,
      `SquareIce.TorusLimit.O1PhysicalNesting.physicalGeometry_dkklm),
    (`SquareIce.TorusLimit.O1PhysicalBandAssembly,
      `SquareIce.ComponentBandBridge.AEActualBandData.physicalBand_mem_iff),
    (`SquareIce.TorusLimit.O1PhysicalBandAssembly,
      `SquareIce.TorusLimit.O1PhysicalNesting.ae_exists_physicalGeometry_dkklm),
    (`SquareIce.Components.O1CommonRectangle,
      `SquareIce.TorusLimit.O1PhysicalNesting.physical_common_rectangle),
    (`SquareIce.Components.O1CommonRectangleClient,
      `SquareIce.TorusLimit.O1PhysicalNesting.physicalBand_common_rectangle),
    (`SquareIce.Components.O1CommonRectangleClient,
      `SquareIce.TorusLimit.O1PhysicalNesting.ae_saturated_physicalBand_common_rectangle)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {module}"
    let privatePrefix := "_private." ++ target.toString ++ "."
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
        logInfo m!"O1E-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"O1E-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"O1E-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"O1E-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"O1E-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"O1E-AUDIT-OK|six modules|allowed=propext,Classical.choice,Quot.sound"
