import SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the actual error budgets
and both direct native consumers. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O2NativeCelwideRegularizationBudget
  let clientModule := `SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient
  let B := `SquareIce.Analysis.O2NativeCelwideRegularizationBudget
  let C := `SquareIce.Analysis.O2NativeCelwideRegularizationBudgetClient
  let expectedSource : Array Name := #[
    B ++ `explicitSupport,
    B ++ `explicitWeights,
    B ++ `residualAmplitude,
    B ++ `residualRate,
    B ++ `regularizationDefectConstant,
    B ++ `residualAmplitude_nonneg,
    B ++ `residualRate_nonneg,
    B ++ `residualRate_lt_one,
    B ++ `regularizationDefectConstant_nonneg,
    B ++ `averageObservable_sub_eq_weighted_differences,
    B ++ `norm_averageObservable_sub_le,
    B ++ `sqrt_nat_pow_of_nonneg,
    B ++ `norm_translate_sub_dyadic_le_residual,
    B ++ `norm_regularizedBand_sub_dyadic_le_residual,
    B ++ `norm_regularizedCutoff_sub_unregularized_le_residual_sum,
    B ++ `residual_sum_le_global,
    B ++ `unaveraged_regularized_sq_defect_le,
    B ++ `norm_translate_sub_sq_eq_integral_multiplier,
    B ++ `integral_lambda_eq_sum_translate_neg_step_sub_sq,
    B ++ `norm_translate_neg_step_sub_explicitAverage,
    B ++ `dirichletBoundConstant,
    B ++ `dirichletBoundConstant_nonneg,
    B ++ `norm_translate_neg_step_sub_regularizedBand_le_dyadic,
    B ++ `norm_translate_neg_step_sub_regularizedCutoff_le,
    B ++ `integral_lambda_regularizedCutoff_le,
    B ++ `combinedErrorConstant,
    B ++ `combinedErrorConstant_nonneg,
    B ++ `explicitWeights_nonneg_of_radius,
    B ++ `sum_explicitWeights_of_radius,
    B ++ `lInfinityDist_mem_explicitSupport_le]
  let expectedClient : Array Name := #[
    C ++ `exists_native_fixedRatio_transverse_linear_explicit_client,
    C ++ `exists_native_fixedRatio_transverse_linear_eventual_explicit_client]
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
          logInfo m!"REG-BUDGET-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"REG-BUDGET-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"REG-BUDGET-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"REG-BUDGET-MODULE-OK|{target}"
    logInfo m!"REG-BUDGET-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"REG-BUDGET-AUDIT-OK|two modules"
  logInfo m!"REG-BUDGET-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
