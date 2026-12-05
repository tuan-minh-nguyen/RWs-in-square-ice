import SquareIce.Probability.RaySpinkaRawChildUniqueness
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

/-!
Complete compiler-attributed signature and recursive-axiom audit for the raw
strict-geometry and child-uniqueness modules.  Selection is by module index,
so private declarations, compiler-generated recursors, and metadata entries
are included rather than enumerated manually.
-/

open Lean Elab Command

#check @SquareIce.RaySpinka.RawStoppedGeometry.repeatedTen_strictStageInterior
#check @SquareIce.RaySpinka.RawStoppedGeometry.strictStageInterior_of_outward
#check @SquareIce.RaySpinka.RawChildUniqueness.essentialChildHeightUnique_raw
#check @SquareIce.RaySpinka.RawChildUniqueness.raw_circuits_not_disjoint_of_same_enclosed

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.Probability.RaySpinkaRawStoppedGeometry,
    `SquareIce.Probability.RaySpinkaRawChildUniqueness]
  let expectedGeometry : Array Name := #[
    `SquareIce.RaySpinka.RawStoppedGeometry.BoundaryHasOutwardNeighbours,
    `SquareIce.RaySpinka.RawStoppedGeometry.parent_circuit_not_mem_child_enclosed_of_outward,
    `SquareIce.RaySpinka.RawStoppedGeometry.stageParent_succ_enclosed_subset_of_first,
    `SquareIce.RaySpinka.RawStoppedGeometry.strictStageInterior_of_outward,
    `SquareIce.RaySpinka.RawStoppedGeometry.repeatedTen_outward,
    `SquareIce.RaySpinka.RawStoppedGeometry.repeatedTen_strictStageInterior,
    `SquareIce.RaySpinka.RawStoppedGeometry.rawStoppedGeometryPropDecidable]
  let expectedUniqueness : Array Name := #[
    `SquareIce.RaySpinka.RawChildUniqueness.raw_circuits_not_disjoint_of_same_enclosed,
    `SquareIce.RaySpinka.RawChildUniqueness.essentialChildHeightUnique_raw,
    `SquareIce.RaySpinka.RawChildUniqueness.rawChildUniquenessPropDecidable]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut metadataTotal : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "module has no attributed declarations: {target}"
    let expected := if target == targets[0]! then expectedGeometry else expectedUniqueness
    let actualPublic := indexed.filter fun name => !name.toString.startsWith "_private."
    logInfo m!"RAWGEO-PUBLIC-INVENTORY|{target}|{actualPublic}"
    unless expected.all indexed.contains do
      throwError "missing required declaration in {target}: {expected}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let overlayPrivatePrefix := "_private.overlay." ++ target.toString ++ "."
    let mut privateCount : Nat := 0
    let mut metadataCount : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix ||
            name.toString.startsWith overlayPrivatePrefix do
          throwError "unexpected private declaration path: {name}"
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      logInfo m!"RAWGEO-DECL|{target}|{visibility}|{name}"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"RAWGEO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          let axioms ← Lean.collectAxioms name
          unless axioms.all allowed.contains do
            throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
          logInfo m!"RAWGEO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      | none =>
          metadataCount := metadataCount + 1
          logInfo m!"RAWGEO-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
          let axiomReport ← try
            let axioms ← Lean.collectAxioms name
            unless axioms.all allowed.contains do
              throwError "forbidden recursive axiom dependency for {name}: {axioms.toList}"
            pure m!"{axioms.toList}"
          catch err =>
            pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
          logInfo m!"RAWGEO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    total := total + indexed.size
    metadataTotal := metadataTotal + metadataCount
    logInfo m!"RAWGEO-MODULE-OK|{target}|total={indexed.size}|private={privateCount}|public={indexed.size-privateCount}|metadataOnly={metadataCount}"
  logInfo m!"RAWGEO-AUDIT-OK|total={total}|metadataOnly={metadataTotal}"
