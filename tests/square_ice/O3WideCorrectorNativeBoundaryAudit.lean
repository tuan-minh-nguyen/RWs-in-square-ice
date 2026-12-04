import SquareIce.Analysis.O3WideCorrectorNativeMacroA4Client
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the non-finite-range native
boundary transport, its primal/dual client, and the actual source/macro client.
Module indices, not namespaces, select every attributed declaration. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let S := `SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
  let C := `SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport.Client
  let A := `SquareIce.Analysis.O3WideCorrectorNativeMacroA4Client
  let targets : Array Name := #[
    `SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport,
    `SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransportClient,
    `SquareIce.Analysis.O3WideCorrectorNativeMacroA4Client]
  let required : Array (Name × Name) := #[
    (targets[0]!, S ++ `integrable_tileStreamBoundaryDefect_of_memLp_four),
    (targets[0]!, S ++ `integrable_global_streamEnergy_of_memLp_four),
    (targets[0]!, S ++ `integral_tile_streamEnergy_eq_global_add_boundary_of_memLp_four),
    (targets[0]!, S ++ `integral_tileStreamBoundaryDefect_le_bounds_of_memLp_four),
    (targets[1]!, C ++ `nativeIntervalAugmentedCellDataMap),
    (targets[1]!, C ++ `memLp_nativeTrialJ_apply),
    (targets[1]!, C ++ `native_trial_boundary_expectation_le_fourth),
    (targets[1]!, C ++ `native_trial_macro_boundary_expectation_exact),
    (targets[1]!, C ++ `native_trial_macro_boundary_log_client),
    (targets[2]!, A ++ `nativeFaceImage_card),
    (targets[2]!, A ++ `exists_nativeIntervalAugmented_cellFaceMaxSq_sq_bound),
    (targets[2]!, A ++ `native_trial_macro_A4_boundary_client),
    (targets[2]!, A ++ `native_trial_macro_A4_log_client)]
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
          logInfo m!"M8-WIDE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M8-WIDE-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}|fullSignatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "compiler-attributed axiom information unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M8-WIDE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      totalAll := totalAll + 1
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M8-WIDE-MODULE-OK|{target}"
    logInfo m!"M8-WIDE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"M8-WIDE-AUDIT-OK|three modules"
  logInfo m!"M8-WIDE-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
