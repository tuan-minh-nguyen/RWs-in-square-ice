import SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalizationClosed
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Analysis.O2NativeCelwideTwoCircuitLocalizationClosed
  let B := `SquareIce.Analysis.O2NativeCelwideTwoCircuit
  let expected : Array Name := #[
    B ++ `potential_eq_two_mul_representative_of_mem_signedCircuit,
    B ++ `boundedInterior_subset_exterior_of_mem_of_two_mul,
    B ++ `potential_eq_zero_of_mem_signedCircuit_of_representative_mem_interior,
    B ++ `exists_zeroConnected_to_signedCircuit_of_representative_not_mem_interior,
    B ++ `potential_eq_of_mem_signedCircuit_of_representative_not_mem_interior,
    B ++ `mem_boundedInterior_of_mem_centeredFaceBox,
    B ++ `native_manuscript_shell_lower_certificate,
    B ++ `exists_native_manuscript_shell_lower_certificate]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  unless expected.all indexed.contains do
    let missing := expected.filter (fun name => !indexed.contains name)
    throwError "required declarations missing: {missing.toList}"
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"LOCALIZATION-CLOSED-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"LOCALIZATION-CLOSED-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"LOCALIZATION-CLOSED-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"LOCALIZATION-CLOSED-DYNAMIC-AUDIT-OK|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
