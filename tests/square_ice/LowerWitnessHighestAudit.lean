import SquareIce.TorusLimit.BacktrackingLowerWitnessHighestClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom audit. Public, generated,
canonical-private and metadata-only entries are retained. -/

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
    `SquareIce.TorusLimit.BacktrackingLowerWitnessHighest,
    `SquareIce.TorusLimit.BacktrackingLowerWitnessHighestClient]
  let expectedSource : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessBelow,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.verticalAreaRank_lt_of_lowerWitness_lists,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactDetour.verticalAreaRank_replacement_lt_of_lowerWitness,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessUpperDetour.of_separatedUpperDetour,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.verticalAreaRank_lt_of_lowerWitnessUpperDetour,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.not_lowerWitnessUpperDetour_verticalHighestCrossing]
  let expectedClient : Array Name := #[
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlacedLoop_signedAgreementCircuit,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlacedLoop_isSimple,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlacedLoop_shoelace,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlacedUpper_selfAvoiding,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlacedLower_selfAvoiding,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.not_separatedBelow_interlacedDetour,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.hasLowerWitness_interlacedDetour,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.verticalAreaRank_interlacedUpper_lt_lower,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.interlaced_lowerWitnessUpperDetour,
    `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient.not_lowerWitnessUpperDetour_interlaced_verticalHighest]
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
          logInfo m!"LOWER-WITNESS-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"LOWER-WITNESS-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"LOWER-WITNESS-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    logInfo m!"LOWER-WITNESS-MODULE-AUDIT-OK|{target}"
    logInfo m!"LOWER-WITNESS-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInfoUnavailable={artifactFailures}"
  logInfo m!"LOWER-WITNESS-AUDIT-OK"
  logInfo m!"LOWER-WITNESS-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadataOnly={grandMetadata}"
