import SquareIce.TorusLimit.PlanarExternalReachabilityClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the exterior
reachability package. Public, generated, canonical-private and metadata-only
entries are retained without filtering. Unavailable axiom attribution fails. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.PlanarExternalRootCycle, #[
      `SquareIce.TorusLimit.exists_root_ordered_planarExternalBoundary_of_isCycles]),
    (`SquareIce.TorusLimit.PlanarExternalWinding, #[
      `SquareIce.TorusLimit.exists_agreementCircuitPolygon_edge_of_consecutivePair,
      `SquareIce.TorusLimit.eq_real_midpoint_of_even_odd_segment_intersection,
      `SquareIce.TorusLimit.winding_ne_of_agreementCircuitPolygon_edge,
      `SquareIce.TorusLimit.winding_ne_of_circuitDiagonal]),
    (`SquareIce.TorusLimit.PlanarExternalReachability, #[
      `SquareIce.TorusLimit.planarExternalBoundary_reachable_of_isCycles,
      `SquareIce.TorusLimit.exists_ordered_planarExternalBoundary_of_isCycles]),
    (`SquareIce.TorusLimit.PlanarExternalReachabilityClient, #[
      `SquareIce.FiniteParentExternalBoundary.ExteriorReachabilityClient.innermost_exists_ordered_planarExternalBoundary_without_reachabilityInput])]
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
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"EXTERIOR-REACHABILITY-FULL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"EXTERIOR-REACHABILITY-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"EXTERIOR-REACHABILITY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + declarations.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomInfoUnavailable
    logInfo m!"EXTERIOR-REACHABILITY-AUDIT-OK|{target}"
    logInfo m!"EXTERIOR-REACHABILITY-MODULE-COUNTS|{target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomInfoUnavailable}"
  logInfo m!"EXTERIOR-REACHABILITY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
  unless unavailableAll == 0 do
    throwError "unavailable axiom attribution for {unavailableAll} metadata artifacts"
