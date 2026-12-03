import SquareIce
import SquareIce.Analysis.O3WideCorrectorInsertionMomentsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the centered weighted
insertion-defect moment estimate and its literal native cumulative client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O3WideCorrectorInsertionMoments
  let clientModule := `SquareIce.Analysis.O3WideCorrectorInsertionMomentsClient
  let B := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments
  let C := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
  let expectedSource : Array Name := #[
    B ++ `norm_add_four_sq_le,
    B ++ `sq_le_cellFaceMaxSq,
    B ++ `streamOperator_norm_sq_le_cellFaceMaxSq,
    B ++ `macroResidual_sub_projected_eq_four_terms,
    B ++ `insertionDefectEnergy_le_four_terms,
    B ++ `integral_streamOperator_norm_sq_le_fourth,
    B ++ `integral_projectedCorrectorDefect_norm_sq_le_fourth,
    B ++ `projectedCorrectorDefect_eq_centered,
    B ++ `integral_projectedCorrectorDefect_norm_sq_le_centered_fourth,
    B ++ `insertionDefectFourthBudget,
    B ++ `integral_insertionDefectEnergy_le_fourthBudget,
    B ++ `integral_sum_tile_insertionDefectEnergy_le_fourthBudget,
    B ++ `oldCorrectorGradient_norm_sq_le_variational,
    B ++ `oldCorrectorGradient_norm_pow_four_le_meanSq,
    B ++ `integral_cellFaceMeanSq_sq_le,
    B ++ `integral_oldCorrectorGradient_norm_pow_four_le,
    B ++ `exists_coherentNativeOldCorrectorGradient_fourth_bound]
  let expectedClient : Array Name := #[
    C ++ `nativeCumulativeCellDataMap,
    C ++ `nativeIntervalCellDataMap,
    C ++ `nativeCumulative_integral_sum_tile_insertionDefectEnergy_le]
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
          logInfo m!"INSERT-MOMENT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"INSERT-MOMENT-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"INSERT-MOMENT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"INSERT-MOMENT-MODULE-OK|{target}"
    logInfo m!"INSERT-MOMENT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"INSERT-MOMENT-AUDIT-OK|two modules"
  logInfo m!"INSERT-MOMENT-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
