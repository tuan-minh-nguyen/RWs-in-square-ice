import SquareIce
import SquareIce.Analysis.O3WideMacroBoundaryComparisonClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for exact macro boundary
comparison and its native deterministic/expectation clients. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O3WideMacroBoundaryComparison
  let clientModule := `SquareIce.Analysis.O3WideMacroBoundaryComparisonClient
  let B := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
  let C := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Client
  let expectedSource : Array Name := #[
    B ++ `tileStreamBoundaryDefect,
    B ++ `tileWeightedGlue_stream_discrepancy,
    B ++ `sum_tileStream_residual_sq,
    B ++ `tileStreamBoundaryDefect_nonneg,
    B ++ `sum_tile_streamEnergy_eq_global_add_boundary,
    B ++ `macro_log_le_two_sqrt,
    B ++ `macro_twelve_log_le_log_of_wide,
    B ++ `macro_inv_pow_le_log_budget,
    B ++ `macro_two_boundary_errors_le_log,
    B ++ `add_scaled_boundary_le_two_errors,
    B ++ `add_scaled_boundary_le_log,
    B ++ `sum_tile_streamEnergy_le_global_add_two_errors,
    B ++ `sum_tile_streamEnergy_le_global_add_log]
  let expectedClient : Array Name := #[
    C ++ `cutoffOne_constantMacro_boundary_client,
    C ++ `cutoffOne_macro_boundary_expectation_exact_client,
    C ++ `cutoffOne_macro_boundary_expectation_log_client]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (mainModule, expectedSource), (clientModule, expectedClient)]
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
          logInfo m!"MACRO-BOUNDARY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          throwError "compiler-attributed declaration lacks a signature: {target}: {name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"MACRO-BOUNDARY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"MACRO-BOUNDARY-MODULE-OK|{target}"
    logInfo m!"MACRO-BOUNDARY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  unless metadataAll = 0 do
    throwError "metadata entries without signatures remain: {metadataAll}"
  logInfo m!"MACRO-BOUNDARY-AUDIT-OK|two modules"
  logInfo m!"MACRO-BOUNDARY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
