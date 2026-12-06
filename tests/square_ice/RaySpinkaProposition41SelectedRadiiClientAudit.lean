import SquareIce.Probability.RaySpinkaProposition41SelectedRadiiClient
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed audit of the selected-radius concrete client,
including private/generated entries and metadata without `ConstantInfo`. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Probability.RaySpinkaProposition41SelectedRadiiClient
  let ns := `SquareIce.RaySpinka.Proposition41SelectedRadii.Client
  let some index := env.getModuleIdx? target
    | throwError "new module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "no compiler-attributed entries: {target}"
  let expected : Array Name := #[
    ns ++ `multiscale_positiveTrace_selectedEastRadius,
    ns ++ `multiscale_completeTrace_selectedEastRadius,
    ns ++ `multiscale_positiveTrace_selectedEastRadius_pos_and_mem,
    ns ++ `closePair_iff_not_isNotClosePair]
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required declarations missing: {missing.toList}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let sourcePrivatePrefix := "_private.src." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix ||
          name.toString.startsWith sourcePrivatePrefix do
        throwError "unexpected private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
        signatures := signatures + 1
        logInfo m!"SR-SIGNATURE|{target}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
        match info with
        | .axiomInfo _ => throwError "custom axiom in new module: {name}"
        | _ => pure ()
    | none =>
        artifacts := artifacts + 1
        logInfo m!"SR-METADATA-NO-CONSTANT-INFO|{target}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom data for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    if (fullEnv.find? name).isNone then
      logInfo m!"SR-METADATA-ACTUAL-AXIOMS|{target}|{name}|{axioms.toList}"
    else
      logInfo m!"SR-AXIOMS|{target}|{name}|{axioms.toList}"
  logInfo m!"SR-AUDIT-OK|module={target}|total={indexed.size}|signatures={signatures}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}|expected={expected.size}"
