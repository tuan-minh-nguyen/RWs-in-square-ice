import SquareIce.Probability.RaySpinkaTwoStepDeepHistoryClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete dynamic module-index signature and axiom audit for the bounded
two-observation source and its concrete six-cone client.  Public, generated
and canonical-private declarations are selected by compiler module
attribution.  Metadata-only entries and unavailable axiom information are
reported rather than silently omitted.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaTwoStepDeepHistory,
    `SquareIce.Probability.RaySpinkaTwoStepDeepHistoryClient]
  let source := `SquareIce.Probability.RaySpinkaTwoStepDeepHistory
  let client := `SquareIce.Probability.RaySpinkaTwoStepDeepHistoryClient
  let required : Array (Name × Name) := #[
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.sourceOutermostChild_of_localAgreement),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.sourceOutermostChild_verticalShift),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.nearGeometry_rawOutermost_sixCone),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.nearGeometry_rawOutermost_of_normalizedView),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.secondObservationOfNormalizedSixCone),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.twoStepHistory),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.twoStepSelf),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.startInterior_twoStepSelf),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.startCurrent_twoStepSelf),
    (source, `SquareIce.RaySpinka.TwoStepDeepHistory.length_twoStepHistory),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixConeRevealed),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.nearTwoAnchor),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.nearTwoAnchor_circuit),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.closedFourAnchor_not_mem_nearTwo),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.closedFour_circuit_avoids_nearTwo),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixConeRevealed_firstAdvance_values),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixSecondObservation),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixTwoStepHistory),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixTwoStepHistorySample),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixTwoStepHistory_initialView),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixSecondObservation_rawOutermost),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixTwoStep_sourceSimpleStoppedIterate),
    (client, `SquareIce.RaySpinka.TwoStepDeepHistory.Client.sixTwoStep_sourceSimpleStoppedIterate_domain)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, origin) =>
      if origin == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    for (module, name) in required do
      if module == target && !indexed.contains name then
        throwError "required declaration {name} is not attributed to {target}"
    let privatePrefixes : Array String := #[
      "_private." ++ target.toString ++ ".",
      "_private.«.ultramath».smx8iu94k.m4." ++ target.toString ++ "."]
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomFailures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless privatePrefixes.any (fun p => name.toString.startsWith p) do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"TWOSTEP-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"TWOSTEP-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"TWOSTEP-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"TWOSTEP-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"TWOSTEP-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"TWOSTEP-AUDIT-OK|bounded two-observation source and concrete six-cone client"
