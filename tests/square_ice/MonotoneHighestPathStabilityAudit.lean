import SquareIce.TorusLimit.MonotoneHighestPathStabilityClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit for the monotone
highest-path stability source and its changed-height client. -/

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
    `SquareIce.TorusLimit.MonotoneHighestPathStability,
    `SquareIce.TorusLimit.MonotoneHighestPathStabilityClient]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  let mut grandUnavailable : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected : Array Name :=
      if target == `SquareIce.TorusLimit.MonotoneHighestPathStability then #[
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.le_globalUpper_of_eqOnUpper,
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.globalUpper_toList_eq_of_eqOnUpper,
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.globalUpper_selfAvoiding_eq_of_eqOnUpper]
      else #[
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneHighestPathStabilityClient.flatUpperTrace,
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneHighestPathStabilityClient.globalUpper_singleScar_toList,
        `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneHighestPathStabilityClient.globalUpper_singleScar_selfAvoiding]
    unless expected.all indexed.contains do
      throwError "a required stability declaration is missing from {target}"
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
          logInfo m!"MONOTONE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"MONOTONE-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomFailures := artifactAxiomFailures + 1
        pure m!"UNAVAILABLE_COMPILER_METADATA: {err.toMessageData}"
      logInfo m!"MONOTONE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    grandUnavailable := grandUnavailable + artifactAxiomFailures
    logInfo m!"MONOTONE-MODULE-AUDIT-OK|{target}"
    logInfo m!"MONOTONE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"MONOTONE-AUDIT-OK"
  logInfo m!"MONOTONE-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadata={grandMetadata}|unavailable={grandUnavailable}"
