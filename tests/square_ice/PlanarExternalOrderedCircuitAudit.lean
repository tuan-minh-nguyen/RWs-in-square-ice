import SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the ordered
planar exterior circuit package. Public, generated, canonical-private and
metadata-only entries are retained without filtering. -/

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
    `SquareIce.TorusLimit.PlanarExternalOrderedCircuit,
    `SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuit,
      `SquareIce.TorusLimit.planarExternalBoundaryGraph),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuit,
      `SquareIce.TorusLimit.planarExternalBoundaryGraph_adj_dual),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuit,
      `SquareIce.TorusLimit.planarExternalBoundaryGraphToDual),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuit,
      `SquareIce.TorusLimit.exists_ordered_planarExternalBoundary_of_isCycles_reachable),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient,
      `SquareIce.FiniteParentExternalBoundary.innermostOrderedComponent),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient,
      `SquareIce.FiniteParentExternalBoundary.innermostExternalGraph_eq_dual),
    (`SquareIce.TorusLimit.PlanarExternalOrderedCircuitClient,
      `SquareIce.FiniteParentExternalBoundary.innermost_exists_ordered_planarExternalBoundary)]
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
        logInfo m!"ORDERED-CIRCUIT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"ORDERED-CIRCUIT-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"ORDERED-CIRCUIT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"ORDERED-CIRCUIT-AUDIT-OK|{target}"
    logInfo m!"ORDERED-CIRCUIT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"ORDERED-CIRCUIT-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
