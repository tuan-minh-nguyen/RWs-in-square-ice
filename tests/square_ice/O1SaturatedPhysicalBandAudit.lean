import SquareIce.Components.O1SaturatedPhysicalBandClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and recursive axiom census for the new
shell-to-saturated-band production module. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Components.O1SaturatedPhysicalBandClient
  let required : Array Name := #[
    `SquareIce.TorusLimit.O1PhysicalNesting.sourceSameScaleCount_pos_iff_exists_isActiveAt,
    `SquareIce.TorusLimit.O1PhysicalNesting.exists_orderedCrossings_of_saturated_isActiveAt,
    `SquareIce.TorusLimit.O1PhysicalNesting.exists_nonempty_saturatedPhysicalBand_of_manuscriptNestedSignedCircuits,
    `SquareIce.TorusLimit.O1PhysicalNesting.exists_saturatedPhysicalBand_orderedCrossings_of_manuscriptNestedSignedCircuits,
    `SquareIce.TorusLimit.O1PhysicalNesting.exists_dyadicScale_measure_positive_sourceCount_and_orderedCrossings]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "production module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "production module has no attributed entries: {target}"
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
      logInfo m!"O1E-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"O1E-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"O1E-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"O1E-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={unavailable}"
  if unavailable ≠ 0 then
    throwError "an axiom/signature result was unavailable for a generated declaration"
  logInfo m!"O1E-AUDIT-OK|allowed=propext,Classical.choice,Quot.sound"
