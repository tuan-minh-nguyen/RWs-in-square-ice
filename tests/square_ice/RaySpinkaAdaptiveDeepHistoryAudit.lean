import SquareIce.Probability.RaySpinkaAdaptiveDeepHistoryClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete dynamic module-index signature and axiom audit for the deep-history
source and paired stopped-recursion client. Public, compiler-generated and
canonical-private declarations are included; metadata-only entries remain
visible and cannot silently disappear.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaAdaptiveDeepHistory,
    `SquareIce.Probability.RaySpinkaAdaptiveDeepHistoryClient]
  let source := `SquareIce.Probability.RaySpinkaAdaptiveDeepHistory
  let client := `SquareIce.Probability.RaySpinkaAdaptiveDeepHistoryClient
  let required : Array (Name × Name) := #[
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.InteriorCurrent),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.Observation),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.Observation.sourceSimpleOutermost_withInterior),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.Observation.exists_sourceSimpleNext_view),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History.law_toMeasure_eq_condition),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History.law_map_terminalInterior),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History.conditionalObservationLaw_eq_product),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History.exists_sourceSimpleStoppedIterate_view),
    (source, `SquareIce.RaySpinka.AdaptiveDeepHistory.History.sourceSimpleStoppedIterate_succ_eq_bind_next),
    (client, `SquareIce.RaySpinka.AdaptiveDeepHistory.Client.paired_stopped_history_views),
    (client, `SquareIce.RaySpinka.AdaptiveDeepHistory.Client.paired_stopped_history_high_view)]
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
        logInfo m!"DEEP-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"DEEP-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"DEEP-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"DEEP-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"DEEP-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"DEEP-AUDIT-OK|source and paired client"
