import SquareIce.TorusLimit.BacktrackingVerticalTerminalObstructionClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the terminal
vertical-rank obstruction. Every public, generated, canonical-private and
metadata-only entry is retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.BacktrackingVerticalTerminalObstruction,
    `SquareIce.TorusLimit.BacktrackingVerticalTerminalObstructionClient]
  let expectedSource : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.highTerminalPath_selfAvoiding,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.highTerminalPath_dropLast_left,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.exists_mem_eq_of_unitStep_chain,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.verticalAreaRank_short_lt_of_getLast_eq_high,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.highTerminalPath_isHighestRightContact,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.verticalHighestCrossing_not_isHighestRightContact]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client.normalizedTerminalCatalogueNonempty,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client.normalized_highTerminalPath_selfAvoiding,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client.verticalHighestCrossing_normalized_eq,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client.normalized_highTerminalPath_isHighestRightContact,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client.normalized_verticalHighestCrossing_not_isHighestRightContact]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == targets[0]! then expectedSource else expectedClient
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactFailures : Nat := 0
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
          logInfo m!"VTTERM-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"VTTERM-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for {name}: {err.toMessageData}"
        artifactFailures := artifactFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"VTTERM-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    logInfo m!"VTTERM-AUDIT-OK|{target}"
    logInfo m!"VTTERM-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInfoUnavailable={artifactFailures}"
  logInfo m!"VTTERM-AUDIT-OK"
  logInfo m!"VTTERM-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadataOnly={grandMetadata}"
