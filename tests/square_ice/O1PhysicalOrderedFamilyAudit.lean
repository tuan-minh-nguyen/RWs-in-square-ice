import SquareIce.Components.O1PhysicalOrderedFamily
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and recursive axiom census for the new actual
ordered-family layer and its shared CleanCrossing and rectification imports.
Shared definitions are deliberately attributed to their canonical modules;
there are no duplicate concatenated declarations in this project. -/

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
    (`SquareIce.Components.O1CleanOuterCrossingClient, #[
      `SquareIce.OrderedRectangleCrossings.CleanCrossing,
      `SquareIce.OrderedRectangleCrossings.exists_cleanCrossing_indices]),
    (`SquareIce.Components.O1CrossingRectification, #[
      `SquareIce.O1CrossingWinding.orientedPolygon_inside,
      `SquareIce.O1CrossingWinding.exists_innerTrace]),
    (`SquareIce.Components.O1PhysicalOrderedFamily, #[
      `SquareIce.O1CrossingWinding.exists_outer_cleanCrossing,
      `SquareIce.O1CrossingWinding.exists_minimal_cleanCrossing,
      `SquareIce.TorusLimit.O1PhysicalNesting.sign_eq_initial_parity_of_alternating,
      `SquareIce.TorusLimit.O1PhysicalNesting.physical_nonempty_orderedCrossingFamily,
      `SquareIce.TorusLimit.O1PhysicalNesting.physical_even_orderedCrossingCount_lowerBound])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, required) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless required.all indexed.contains do
      let missing := required.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut unavailable : Nat := 0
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
        logInfo m!"O1G-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"O1G-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        unavailable := unavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"O1G-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"O1G-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={unavailable}"
  logInfo m!"O1G-AUDIT-OK|allowed=propext,Classical.choice,Quot.sound"
