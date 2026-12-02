import SquareIce.Probability.DKKLMSquareLowCircuitClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete compiler-attributed inventory for the native exact square low-circuit
theorem and its canonical parity client.  Every public/generated/private/metadata
entry is retained.  Available entries receive full `@` signatures.  Every
entry must have an individual axiom report; an unavailable report is an error. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.DKKLMSquareLowCircuit, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.evenFace_of_mem_squareEvenBoundary,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.squareEvenZeroBoundary_apply_zero,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.squareEvenBoundaryWalk_eq_zero_of_extension,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.evenSpin_squareEvenBoundaryWalk_eq_one_of_extension,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.exists_squareEvenBoundary_zeroCircuit_enclosure,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.signedAgreementCircuit_squareEvenBoundaryWalk_one]),
    (`SquareIce.Probability.DKKLMSquareLowCircuitClient, #[
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client.globalParityHeight,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client.globalParityHeight_agrees_squareZeroReference,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client.client_n_one_exactLowCircuit,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client.client_n_one_enclosure,
      `SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client.client_n_one_length])]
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
        logInfo m!"LOWCIRCUIT-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"LOWCIRCUIT-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"LOWCIRCUIT-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"LOWCIRCUIT-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
