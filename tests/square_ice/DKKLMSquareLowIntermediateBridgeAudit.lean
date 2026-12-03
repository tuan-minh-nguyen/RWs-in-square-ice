import SquareIce.Probability.DKKLMSquareLowIntermediateBridgeClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the modified square enclosure,
its agreement-surrounds wrapper and the native first-scale client.  Every
public/generated/private/metadata entry is retained.  Available entries receive
full `@` signatures; every entry gets an individual axiom report. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.DKKLMSquareEnclosure, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.squareEvenBoundary_signedCircuit_surrounds_of_mem_openSquare]),
    (`SquareIce.Probability.DKKLMSquareLowIntermediateBridge, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds.exactLowCircuit_surrounds_of_mem_openSquare,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds.exactLowCircuit_surrounds_add_one]),
    (`SquareIce.Probability.DKKLMSquareLowIntermediateBridgeClient, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds.Client.client_exactLowCircuit_agreementSurrounds])]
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
        logInfo m!"LOWBRIDGE-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"LOWBRIDGE-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"LOWBRIDGE-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"LOWBRIDGE-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
