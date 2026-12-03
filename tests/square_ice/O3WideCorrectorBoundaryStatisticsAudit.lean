import SquareIce.Analysis.O3WideCorrectorBoundaryStatisticsClient
import SquareIce.Analysis.O3WideCorrectorSourceMoments
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the bounded m7 native
source/boundary-statistics package. Every declaration attributed to the four
candidate modules is checked, including generated and private declarations. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let B := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport
  let expected0 : Array Name := #[
    B ++ `boundaryEdgeMask,
    B ++ `boundaryEdgeMask_nonneg,
    B ++ `boundaryEdgeMask_eq_zero_or_one,
    B ++ `boundaryWeightedEnergy,
    B ++ `boundaryWeightedEnergy_eq_norm_sq_of_vanish,
    B ++ `tileStreamDiscrepancy,
    B ++ `tileStreamDiscrepancy_horizontal_interior,
    B ++ `tileStreamDiscrepancy_vertical_interior,
    B ++ `tileStreamDiscrepancy_eq_boundaryWeightedEnergy,
    B ++ `tileStreamBoundaryDefect_eq_boundaryWeightedEnergy,
    B ++ `boundary_coordWeight_sum,
    B ++ `horizontal_boundaryMask_weight_sum,
    B ++ `vertical_boundaryMask_weight_sum,
    B ++ `boundaryMask_weight_sum_smallSquare,
    B ++ `boundaryWeightedEnergy_le_two_inv_mul,
    B ++ `tileStreamBoundaryDefect_le_two_inv_mul,
    B ++ `inv_coordWeight_le_two,
    B ++ `faceA_abs_le,
    B ++ `faceB_abs_le,
    B ++ `horizontalIncident_abs_le,
    B ++ `verticalIncident_abs_le,
    B ++ `streamOperator_horizontal_abs_le,
    B ++ `streamOperator_vertical_abs_le,
    B ++ `tileStreamDiscrepancy_sq_le_of_caps,
    B ++ `tileStreamBoundaryDefect_le_of_caps]
  let B1 := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
  let expected1 : Array Name := #[
    B1 ++ `cellEdgeMaxSq,
    B1 ++ `cellEdgeMaxSq_nonneg,
    B1 ++ `sq_le_cellEdgeMaxSq,
    B1 ++ `abs_le_sqrt_cellFaceMaxSq,
    B1 ++ `abs_le_sqrt_cellEdgeMaxSq,
    B1 ++ `integrable_tileStreamBoundaryDefect_finiteRange,
    B1 ++ `integrable_global_streamEnergy_finiteRange,
    B1 ++ `integral_tile_streamEnergy_eq_global_add_boundary_finiteRange,
    B1 ++ `integral_cap_sq_mul_le_sqrt_fourth,
    B1 ++ `integral_tileStreamBoundaryDefect_le_cap_moments,
    B1 ++ `integral_tileStreamBoundaryDefect_le_fourth]
  let B2 := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics.Client
  let expected2 : Array Name := #[
    B2 ++ `nativeCumulativeInterval_macro_boundary_expectation_exact,
    B2 ++ `sqrt_cellFaceMaxSq_pow_four,
    B2 ++ `sqrt_cellEdgeMaxSq_pow_four,
    B2 ++ `nativeCumulativeInterval_boundary_expectation_le_fourth,
    B2 ++ `nativeCumulativeInterval_macro_boundary_log_client]
  let B3 := `SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.SourceMoments
  let expected3 : Array Name := #[
    B3 ++ `nativeFaceImage,
    B3 ++ `nativeFaceImage_nonempty,
    B3 ++ `nativeIntervalCellDataMap_eq_normalizedBandBetween,
    B3 ++ `normalizedBandBetween_sq_le_finiteSetMaxSq,
    B3 ++ `cellFaceMaxSq_le_finiteSetMaxSq_translate,
    B3 ++ `integrable_originalInterval_finiteSetMaxSq_sq_translate,
    B3 ++ `exists_nativeInterval_cellFaceMaxSq_sq_bound]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.O3WideCorrectorBoundarySupport, expected0),
    (`SquareIce.Analysis.O3WideCorrectorBoundaryStatistics, expected1),
    (`SquareIce.Analysis.O3WideCorrectorBoundaryStatisticsClient, expected2),
    (`SquareIce.Analysis.O3WideCorrectorSourceMoments, expected3)]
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
          logInfo m!"M7-BOUNDARY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M7-BOUNDARY-COMPILER-METADATA-NO-SIGNATURE|{target}|{name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M7-BOUNDARY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M7-BOUNDARY-MODULE-OK|{target}"
    logInfo m!"M7-BOUNDARY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"M7-BOUNDARY-METADATA-NO-SIGNATURE-ACKNOWLEDGED|{metadataAll}"
  logInfo m!"M7-BOUNDARY-AUDIT-OK|four modules"
  logInfo m!"M7-BOUNDARY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
