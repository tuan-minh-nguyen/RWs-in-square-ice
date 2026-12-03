import SquareIce
import SquareIce.Analysis.O3WideCorrectorGluingClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for deterministic global wide
corrector gluing and its native downstream client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O3WideCorrectorGluing
  let clientModule := `SquareIce.Analysis.O3WideCorrectorGluingClient
  let B := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
  let C := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Client
  let expectedSource : Array Name := #[
    B ++ `tileWeightedGlue,
    B ++ `tileFiberSum,
    B ++ `sum_tileFiber,
    B ++ `inner_tileWeightedGlue,
    B ++ `tileWeightedGlue_restrict,
    B ++ `tileWeightedGlue_add,
    B ++ `tileWeightedGlue_sub,
    B ++ `normSq_tileWeightedGlue_le,
    B ++ `tileWeightedGlue_stream,
    B ++ `oldCorrectorGradient_eq_dirichletGradient,
    B ++ `tileOldCorrectionPotential,
    B ++ `restrictTile_tileOldCorrectionPotential,
    B ++ `tileOldCorrectionPotential_mem_dirichlet,
    B ++ `gluedInsertedPrimal,
    B ++ `restrictTile_gluedInsertedPrimal,
    B ++ `gluedInsertedDual,
    B ++ `insertedDual_sub_macroDual_mem_solZero,
    B ++ `gluedInsertedDual_sub_mem_solZero,
    B ++ `gluedInsertedPrimal_sub_datum_mem_potZero,
    B ++ `gluedInsertedDual_sub_stream_gluedInsertedPrimal,
    B ++ `gluedCompetitorEnergy_le_sum_tile,
    B ++ `cellCoarse_le_gluedCompetitorEnergy,
    B ++ `cellCoarse_le_sum_tile_insertedCompetitorEnergy,
    B ++ `insertionPrimalCross,
    B ++ `insertionDualCross,
    B ++ `insertionDefectEnergy,
    B ++ `streamEnergy_insertedCompetitor_eq_old_add_defects,
    B ++ `streamEnergy_insertedCompetitor_le_two_old_add_two_defect,
    B ++ `sum_tile_insertedCompetitorEnergy_eq,
    B ++ `cellCoarse_le_two_tile_old_add_two_defect,
    B ++ `cumulativeNormalized_cellCoarse_le_two_tile_old_add_two_defect]
  let expectedClient : Array Name := #[
    C ++ `cutoffOne_constantMacro_tiled_client]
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
          logInfo m!"GLUING-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"GLUING-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"GLUING-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"GLUING-MODULE-OK|{target}"
    logInfo m!"GLUING-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"GLUING-AUDIT-OK|two modules"
  logInfo m!"GLUING-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
