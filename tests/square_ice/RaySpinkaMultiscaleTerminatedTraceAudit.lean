import SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
actual multiscale stopped raw histories and their finite-law clients. Every public,
generated, canonical-private, and metadata-only entry is retained. Missing
signatures or axiom attribution are reported explicitly and forbidden axioms
are hard failures. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
    `SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.enclosed_subset_diamond_zero_of_circuit_radius_zero),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_zero_next),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_stageParent_positive_prefix),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_stageParent_terminal),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_isStoppedTrace),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_complete_essentialTrace),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_complete_domainTrace),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_complete_length),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTrace,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.multiscale_complete_loss),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.multiscaleStop_isStoppedTrace),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.multiscaleStop_firstStoppedFuel_le),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.multiscaleStop_sourceCounts_stable),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.multiscaleStopLaw_completeStopped_ae),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.multiscaleStopLaw_completeStopped_probability),
    (`SquareIce.Probability.RaySpinkaMultiscaleTerminatedTraceClient,
      `SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client.amplifiedStoppedLaw_completeStopped_probability)]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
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
          logInfo m!"TERMINATED-TRACE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"TERMINATED-TRACE-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"TERMINATED-TRACE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"TERMINATED-TRACE-MODULE-OK|{target}"
    logInfo m!"TERMINATED-TRACE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"TERMINATED-TRACE-AUDIT-OK|two terminated trace modules"
  logInfo m!"TERMINATED-TRACE-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
