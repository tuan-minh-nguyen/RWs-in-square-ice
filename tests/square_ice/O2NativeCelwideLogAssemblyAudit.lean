import SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the logarithmic native
assembly and its downstream client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O2NativeCelwideLogAssembly
  let clientModule := `SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
  let B := `SquareIce.Analysis.O2NativeCelwideLogAssembly
  let C := `SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
  let expectedSource : Array Name := #[
    B ++ `fixedRatioBlock,
    B ++ `fixedRatioBlock_pairwiseDisjoint,
    B ++ `fixedRatioBlock_biUnion_subset,
    B ++ `norm_regularizedCutoff_sq_mono,
    B ++ `fixedRatioBlock_sum_lower,
    B ++ `norm_unregularizedCutoff_sq_eq_sum,
    B ++ `unregularized_fixedRatioBlock_secondMoment_lower,
    B ++ `log_dyadicScale_ratio_add,
    B ++ `unregularized_fixedRatioBlock_log_lower,
    B ++ `unregularized_log_secondMoment_lower,
    B ++ `regularized_secondMoment_lower_of_unregularized,
    B ++ `exists_native_fixedRatio_transverse_log_sandwich,
    B ++ `transverse_linear_growth_of_error_budget]
  let expectedClient : Array Name := #[
    C ++ `exists_native_fixedRatio_transverse_linear_client]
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
          logInfo m!"LOG-ASSEMBLY-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"LOG-ASSEMBLY-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"LOG-ASSEMBLY-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"LOG-ASSEMBLY-MODULE-OK|{target}"
    logInfo m!"LOG-ASSEMBLY-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"LOG-ASSEMBLY-AUDIT-OK|two modules"
  logInfo m!"LOG-ASSEMBLY-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
