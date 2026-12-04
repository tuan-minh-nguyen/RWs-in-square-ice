import SquareIce.Analysis.O3WideCorrectorMacroMomentsClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the native macro trial
moments and their downstream `A₄` client. Every declaration attributed to
both candidate modules is enumerated, including local/private declarations. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let N := `SquareIce.Analysis.O3WideCorrectorMacroMoments
  let C := `SquareIce.Analysis.O3WideCorrectorMacroMomentsClient
  let expectedSource : Array Name := #[
    N ++ `norm_toLp_pow_four,
    N ++ `integral_pow_four_le_of_toReal_eLpNorm,
    N ++ `norm_spatialReal_toLp_le,
    N ++ `cellEdgeMaxSq_sq_le_sum,
    N ++ `edgeDirection,
    N ++ `edgeBase,
    N ++ `nativeTrialF_apply,
    N ++ `memLp_nativeTrialF_apply,
    N ++ `lpRealPart,
    N ++ `memLp_lpRealPart,
    N ++ `eLpNorm_lpRealPart_le,
    N ++ `norm_lpRealPart_toLp_le,
    N ++ `lpRealPart_cutoffForwardGradientLp_ae,
    N ++ `nativeTrialF_ae_eq_cutoff,
    N ++ `norm_nativeTrialF_toLp_le_of_gradient_bound,
    N ++ `native_trial_edge_fourth_moment,
    N ++ `integrable_cellEdgeMaxSq_sq_of_memLp,
    N ++ `integral_cellEdgeMaxSq_sq_le_sum_of_memLp,
    N ++ `native_trial_cellEdgeMaxSq_second_moment]
  let expectedClient : Array Name := #[
    C ++ `nativeMacroA4Summand,
    C ++ `native_trial_macro_A4_client]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Analysis.O3WideCorrectorMacroMoments, expectedSource),
    (`SquareIce.Analysis.O3WideCorrectorMacroMomentsClient, expectedClient)]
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
          logInfo m!"M8-MACRO-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"M8-MACRO-COMPILER-METADATA-NO-SIGNATURE|{target}|{visibility}|{name}"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"M8-MACRO-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"M8-MACRO-MODULE-OK|{target}"
    logInfo m!"M8-MACRO-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"M8-MACRO-AUDIT-OK|two modules"
  logInfo m!"M8-MACRO-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
