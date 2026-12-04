import SquareIce.Analysis.O3CelwideEnergyReplacementMomentsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index, signature and axiom audit for the exact
expected finite-cell energy replacement and its native smooth-trial client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let S := `SquareIce.Analysis.O3CelwideEnergyReplacementMoments
  let C := `SquareIce.Analysis.O3CelwideEnergyReplacementMomentsClient
  let targets : Array Name := #[
    `SquareIce.Analysis.O3CelwideEnergyReplacementMoments,
    `SquareIce.Analysis.O3CelwideEnergyReplacementMomentsClient]
  let required : Array (Name × Name) := #[
    (targets[0]!, S ++ `memLp_spatial_trialF_apply),
    (targets[0]!, S ++ `memLp_extend_cutoff_spatialReal),
    (targets[0]!, S ++ `memLp_spatial_trialJ_apply),
    (targets[0]!, S ++ `memLp_edgeField_two_of_coordinates),
    (targets[0]!, S ++ `memLp_linearMap_two),
    (targets[0]!, S ++ `integrable_inner_two),
    (targets[0]!, S ++ `memLp_pair_two),
    (targets[0]!, S ++ `integrable_streamEnergy_two),
    (targets[0]!, S ++ `integrable_fieldReplacementDefect_two),
    (targets[0]!, S ++ `integrable_streamReplacementDefect_two),
    (targets[0]!, S ++ `memLp_residualTransform_two),
    (targets[0]!, S ++ `memLp_fieldDefectPair_two),
    (targets[0]!, S ++ `memLp_streamDefectPair_two),
    (targets[0]!, S ++ `integrable_replacementCrossTerm_two),
    (targets[0]!, S ++ `integral_streamEnergy_field_and_stream_replacement_eq_cosine),
    (targets[0]!, S ++ `integral_streamEnergy_field_and_stream_replacement_le),
    (targets[1]!, C ++ `memLp_smoothNativeTrialF_apply),
    (targets[1]!, C ++ `memLp_smoothNativeTrialJ_apply),
    (targets[1]!, C ++ `memLp_smoothManuscriptTrialF_apply),
    (targets[1]!, C ++ `memLp_smoothManuscriptTrialJ_apply),
    (targets[1]!, C ++ `native_to_manuscript_integrable_replacementCrossTerm),
    (targets[1]!, C ++ `native_to_manuscript_expected_energy_replacement_eq_cosine),
    (targets[1]!, C ++ `native_to_manuscript_expected_energy_replacement_le)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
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
        throwError "required declaration absent from {target}: {name}"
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
          logInfo m!"ENERGY-REPL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"ENERGY-REPL-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}|fullSignatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "compiler-attributed axiom information unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"ENERGY-REPL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      totalAll := totalAll + 1
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"ENERGY-REPL-MODULE-OK|{target}"
    logInfo m!"ENERGY-REPL-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"ENERGY-REPL-AUDIT-OK|two modules"
  logInfo m!"ENERGY-REPL-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
