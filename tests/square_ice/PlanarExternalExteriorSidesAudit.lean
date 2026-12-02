import SquareIce.TorusLimit.PlanarExternalExteriorSidesClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the planar
exterior interface package. Public, generated, canonical-private and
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
    `SquareIce.TorusLimit.PlanarExternalExteriorSides,
    `SquareIce.TorusLimit.PlanarExternalExteriorSidesClient]
  let required : Array (Name × Name) := #[
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.mem_planarExternalBoundary_southeast_iff_planarExteriorSideCut),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.mem_planarExternalBoundary_southwest_iff_planarExteriorSideCut),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.mem_planarExternalBoundary_iff_planarExteriorSideData),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSides,
      `SquareIce.TorusLimit.planarExternalBoundaryEdges_eq_planarExteriorSideData),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSidesClient,
      `SquareIce.FiniteParentExternalBoundary.innermost_orientedExternalEdge_planarExteriorSideData),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSidesClient,
      `SquareIce.FiniteParentExternalBoundary.innermost_northeast_planarExteriorSideCut_client),
    (`SquareIce.TorusLimit.PlanarExternalExteriorSidesClient,
      `SquareIce.FiniteParentExternalBoundary.innermost_northeast_mem_planarExternalBoundary_client)]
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
        logInfo m!"EXTERIOR-SIDES-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"EXTERIOR-SIDES-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"EXTERIOR-SIDES-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomFailures
    logInfo m!"EXTERIOR-SIDES-AUDIT-OK|{target}"
    logInfo m!"EXTERIOR-SIDES-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
  logInfo m!"EXTERIOR-SIDES-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
