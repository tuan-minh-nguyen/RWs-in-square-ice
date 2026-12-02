import SquareIce.TorusLimit.BacktrackingUpperDetourSurgeryClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for arbitrary-
backtracking upper-contact detour surgery and its actual-environment clients.
Every public, generated, canonical-private and metadata-only entry is retained.
Available declarations receive full-`@` signatures and printed/collected axiom
reports. -/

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
    `SquareIce.TorusLimit.BacktrackingUpperDetourSurgery,
    `SquareIce.TorusLimit.BacktrackingUpperDetourSurgeryClient]
  let expectedSource : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.exists_upperContactDetour_of_sharedPrefix,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactDetour.selfAvoidingPathCrossingAtStartIndex_replacement,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactDetour.exists_selfAvoidingPathCrossingAtStartIndex_replacement_of_sharedPrefix,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactDetour.lowerPrefix_disjoint_replacement]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient.naiveSharedPrefixContactOutput_strictly_dominated,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient.normalized_lexEnvelope_upperContactSurgery,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient.normalized_lexNontrivialContactDetour_replacement_selfAvoiding,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient.normalized_lexEnvelope_contactConstructed_replacement]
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
          logInfo m!"UPPER-DETOUR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"UPPER-DETOUR-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"UPPER-DETOUR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    logInfo m!"UPPER-DETOUR-MODULE-AUDIT-OK|{target}"
    logInfo m!"UPPER-DETOUR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInfoUnavailable={artifactFailures}"
  logInfo m!"UPPER-DETOUR-AUDIT-OK"
  logInfo m!"UPPER-DETOUR-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadataOnly={grandMetadata}"
