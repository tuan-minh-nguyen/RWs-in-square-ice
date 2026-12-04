import SquareIce.Analysis.O3WideCorrectorCelisoCellPairingClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the native `celiso`
paired-cell source and its actual adjacent-tile/symmetric-law clients.  Module
indices, not namespace prefix guesses, select every attributed declaration. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let S := `SquareIce.Analysis.O3WideCorrectorCelisoCellPairing
  let C := `SquareIce.Analysis.O3WideCorrectorCelisoCellPairing.Client
  let targets : Array Name := #[
    `SquareIce.Analysis.O3WideCorrectorCelisoCellPairing,
    `SquareIce.Analysis.O3WideCorrectorCelisoCellPairingClient]
  let required : Array (Name × Name) := #[
    (targets[0]!, S ++ `adjacentMeanCellDiagonalError),
    (targets[0]!, S ++ `fixedBandCelisoDiagonalDifferenceVector),
    (targets[0]!, S ++ `fixedBandCelisoDiagonal_sub_eq_diagonal),
    (targets[0]!, S ++ `fixedBandCelisoDiagonal_sub_norm),
    (targets[0]!, S ++ `adjacentMeanCellDiagonalError_fixedBand),
    (targets[0]!, S ++ `cumulativeNormalizedMeanCellMatrix_sub_norm_celiso),
    (targets[0]!, S ++ `native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm_celiso),
    (targets[0]!, S ++ `integral_native_cumulativeNormalized_pair_discrepancy_norm_celiso),
    (targets[1]!, C ++ `nativeHorizontalTileDatumMap),
    (targets[1]!, C ++ `smallSquare_horizontal_phaseIncrement),
    (targets[1]!, C ++ `integral_twoHorizontalTiles_pair_discrepancy_norm_celiso),
    (targets[1]!, C ++ `symmetricModel_twoHorizontalTiles_pair_discrepancy_norm_celiso)]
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
          logInfo m!"M6-G-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M6-G-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}|fullSignatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "compiler-attributed axiom information unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M6-G-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      totalAll := totalAll + 1
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M6-G-MODULE-OK|{target}"
    logInfo m!"M6-G-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"M6-G-AUDIT-OK|two modules"
  logInfo m!"M6-G-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
