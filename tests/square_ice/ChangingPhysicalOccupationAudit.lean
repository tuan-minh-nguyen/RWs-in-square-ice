/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingTiledPhysicalOccupationClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
changing physical-occupation modules.  Public, generated, private and metadata
entries are all retained; no name-based filtering is performed. -/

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
    `SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
    `SquareIce.Probability.ChangingTiledPhysicalOccupationClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.tendsto_normalizedChangingIntegratedPhysicalDensity),
    (`SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.tendsto_normalizedChangingCorrectedSecondMoment_of_occupation),
    (`SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.tendsto_normalizedChangingCorrectedRealSecondMoment_of_occupation),
    (`SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.stronglyMeasurable_changingNormalizedCorrectedRealSecondMoment_environment),
    (`SquareIce.Probability.ChangingCorrectedPhysicalOccupation,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.tendsto_integral_annealedChangingCorrectedTerminalCoordinate_sq_of_occupation),
    (`SquareIce.Probability.ChangingTiledPhysicalOccupationClient,
      `SquareIce.FullPlaneWalk.ChangingCorrectedPhysicalOccupation.tendsto_integral_annealedChangingTiledTerminalCoordinate_sq_of_occupation)]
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
        logInfo m!"CHANGING-OCCUPATION-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"CHANGING-OCCUPATION-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"CHANGING-OCCUPATION-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"CHANGING-OCCUPATION-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"CHANGING-OCCUPATION-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"CHANGING-OCCUPATION-AUDIT-OK|two modules"
