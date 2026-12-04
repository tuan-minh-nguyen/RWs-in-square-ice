import SquareIce.Probability.RaySpinkaRawReferenceCertificatesClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete dynamic module-index signature and axiom audit for the raw-reference
source and concrete downstream client.  Every public, generated and canonical
private declaration is selected by compiler module attribution.  Metadata-only
entries and unavailable axiom information are logged explicitly.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaRawReferenceCertificates,
    `SquareIce.Probability.RaySpinkaRawReferenceCertificatesClient]
  let source := `SquareIce.Probability.RaySpinkaRawReferenceCertificates
  let client := `SquareIce.Probability.RaySpinkaRawReferenceCertificatesClient
  let required : Array (Name × Name) := #[
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.sourceOutermostChild_of_currentView_eq),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.sourceOutermostChild_of_genuineSelection),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.observationOfGenuineSelection),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.sourceOutermostChild_of_genuineSelection_of_envelopes),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.observationOfGenuineSelectionOfEnvelopes),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.interiorCurrentOfExtension),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.interiorCurrentOfInitial),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.currentView_interiorCurrentOfInitial),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.observationOfRevealedFiber),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.oneStepSelf),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.exists_sourceSimpleNext_view_oneStepSelf),
    (source, `SquareIce.RaySpinka.RawReferenceCertificates.exists_sourceSimpleStoppedIterate_one_revealedFiber),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceObservation),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceObservation_rawOutermost),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceHistory),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceHistorySample),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceHistory_initialView),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixSourceSimpleStoppedIterate_one),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixReferenceHistory_terminalView),
    (client, `SquareIce.RaySpinka.RawReferenceCertificates.Client.sixSourceSimpleStoppedIterate_one_domain)]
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
      "_private.«.ultramath».smx8dnpet.m1." ++ target.toString ++ "."]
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
        logInfo m!"RAWREF-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"RAWREF-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"RAWREF-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"RAWREF-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"RAWREF-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"RAWREF-AUDIT-OK|raw reference source and concrete history client"
