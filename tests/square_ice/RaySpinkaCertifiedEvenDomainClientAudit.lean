import SquareIce.Probability.RaySpinkaCertifiedEvenDomainClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option maxHeartbeats 800000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index signature and axiom audit.  The two original
maximal-domain candidates, their original search dependency, and the new
normalization client are all covered, including private, generated, and
metadata-only entries. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.RaySpinkaMaximalEvenDomain, #[
      `SquareIce.RaySpinka.MaximalEvenDomain.admissible_filled_union,
      `SquareIce.RaySpinka.MaximalEvenDomain.exists_largest,
      `SquareIce.RaySpinka.MaximalEvenDomain.boundary_height_constant]),
    (`SquareIce.Probability.RaySpinkaMaximalDomainSearch, #[]),
    (`SquareIce.Probability.RaySpinkaCertifiedEvenDomain, #[
      `SquareIce.RaySpinka.MaximalEvenDomain.exists_admissible_of_certifiedLoop]),
    (`SquareIce.Probability.RaySpinkaCertifiedEvenDomainClient, #[
      `SquareIce.RaySpinka.MaximalEvenDomain.internalBoundary_nonempty,
      `SquareIce.RaySpinka.MaximalEvenDomain.exists_constant_boundary_height_six,
      `SquareIce.RaySpinka.MaximalEvenDomain.exists_normalizedHeight01_of_certifiedLoop])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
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
        logInfo m!"O1MED-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"O1MED-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"O1MED-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + declarations.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomInfoUnavailable
    logInfo m!"O1MED-MODULE-COUNTS|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomInfoUnavailable}"
  logInfo m!"O1MED-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  logInfo m!"O1MED-AUDIT-OK|original candidates and certified normalization client"
