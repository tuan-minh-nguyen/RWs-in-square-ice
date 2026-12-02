import SquareIce.Probability.DCKMOGeneratedDomainApplicationClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the DCKMO generated-domain application and its native square clients.  Every generated/private/metadata-only entry
is retained.  Available entries receive full `@` signatures and axiom checks. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.DCKMOGeneratedDomainApplication, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.DCKMOGeneratedDomainCircuitInput,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.dckmoGeneratedHomEquivSignedHom,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.dckmoOrdinaryAnnulusCircuit_to_closedSquare,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.signedHomTransport,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.exists_pos_flatSquareCircuitProbability_height102_of_dckmo,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.exists_pos_square_height100_circuit_probability_of_dckmo]),
    (`SquareIce.Probability.DCKMOGeneratedDomainApplicationClient, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.Client.native_flat_height102_at_cited_threshold,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.Client.native_outer_height100_at_cited_threshold])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomInfoUnavailable : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"DCKMO-APPLICATION-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"DCKMO-APPLICATION-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"DCKMO-APPLICATION-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"DCKMO-APPLICATION-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
