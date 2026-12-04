import SquareIce.Analysis.O3WideCorrectorNativeCellPairingClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for native paired mean-cell
identities, their explicit nondegenerate block and the native one-sided client.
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
  let S := `SquareIce.Analysis.O3WideCorrectorNativeCellPairing
  let C := `SquareIce.Analysis.O3WideCorrectorNativeCellPairing.Client
  let targets : Array Name := #[
    `SquareIce.Analysis.O3WideCorrectorNativeCellPairing,
    `SquareIce.Analysis.O3WideCorrectorNativeCellPairingClient]
  let required : Array (Name × Name) := #[
    (targets[0]!, S ++ `datumCoordinates),
    (targets[0]!, S ++ `quadraticAction_toEuclideanCLM),
    (targets[0]!, S ++ `paired_meanCellQuadratic_discrepancy),
    (targets[0]!, S ++ `paired_meanCellQuadratic_discrepancy_norm),
    (targets[0]!, S ++ `fixedPhaseMeanCellMatrix_adjacent_average),
    (targets[0]!, S ++ `cumulativeNormalizedMeanCellMatrix_isSymm),
    (targets[0]!, S ++ `cumulativeNormalizedMeanCellMatrix_adjacent_average),
    (targets[0]!, S ++ `native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy),
    (targets[0]!, S ++ `native_cumulativeNormalized_paired_meanCellQuadratic_discrepancy_norm),
    (targets[1]!, C ++ `fixedBandCelisoDiagonal_isSymm),
    (targets[1]!, C ++ `meanCellQuadratic_fixedBand_potential_basis),
    (targets[1]!, C ++ `meanCellQuadratic_fixedBand_flux_basis),
    (targets[1]!, C ++ `fixedBand_one_two_paired_discrepancy),
    (targets[1]!, C ++ `fixedBand_one_two_paired_discrepancy_abs),
    (targets[1]!, C ++ `native_cumulativeNormalized_paired_meanCellQuadratic_sum_le_of_controls)]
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
          logInfo m!"M8-PAIR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
          match info with
          | .axiomInfo _ => throwError "custom axiom in candidate module: {name}"
          | _ => pure ()
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M8-PAIR-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}|fullSignatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "compiler-attributed axiom information unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M8-PAIR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
      totalAll := totalAll + 1
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M8-PAIR-MODULE-OK|{target}"
    logInfo m!"M8-PAIR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"M8-PAIR-AUDIT-OK|two modules"
  logInfo m!"M8-PAIR-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
