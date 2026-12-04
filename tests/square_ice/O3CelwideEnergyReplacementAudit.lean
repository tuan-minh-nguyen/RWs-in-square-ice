import SquareIce.Analysis.O3CelwideEnergyReplacementClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index, signature, `#print axioms`, and
`collectAxioms` audit for the scalar-wide energy replacement and its native
client.  Compiler-attributed private and metadata-only entries are included. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let N := `SquareIce.Analysis.O3CelwideEnergyReplacement
  let C := `SquareIce.Analysis.O3CelwideEnergyReplacementClient
  let expectedSource : Array Name := #[
    N ++ `fieldReplacementDefect,
    N ++ `streamReplacementDefect,
    N ++ `fieldDefectPair,
    N ++ `streamDefectPair,
    N ++ `norm_fieldDefectPair_sq,
    N ++ `norm_streamDefectPair_sq,
    N ++ `residualTransform_field_replacement,
    N ++ `residualTransform_stream_replacement,
    N ++ `residualTransform_field_and_stream_replacement,
    N ++ `streamEnergy_field_replacement_le,
    N ++ `streamEnergy_stream_replacement_le,
    N ++ `streamEnergy_field_and_stream_replacement_le,
    N ++ `replacementCrossTerm,
    N ++ `streamEnergy_field_and_stream_replacement_eq_cosine,
    N ++ `streamEnergy_field_replacement_le_expanded,
    N ++ `streamEnergy_stream_replacement_le_expanded,
    N ++ `streamEnergy_field_and_stream_replacement_le_expanded,
    N ++ `native_streamEnergy_field_and_stream_replacement_le]
  let expectedClient : Array Name := #[
    C ++ `native_to_manuscript_streamEnergy_replacement_le,
    C ++ `native_to_manuscript_streamEnergy_replacement_eq_cosine,
    C ++ `native_to_manuscript_sameStream_energy_replacement_le]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[(N, expectedSource), (C, expectedClient)]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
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
          logInfo m!"CELREPL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CELREPL-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CELREPL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CELREPL-MODULE-OK|{target}"
    logInfo m!"CELREPL-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CELREPL-AUDIT-OK|two modules"
  logInfo m!"CELREPL-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
