import SquareIce.Analysis.NonperiodicSignedCovarianceBudgetClient
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and axiom audit for the
signed covariance comparison and its native clients. Public, generated,
private, and metadata-only entries are retained. Unavailable attribution fails. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.NonperiodicSignedCovarianceBudget
  let clientModule := `SquareIce.Analysis.NonperiodicSignedCovarianceBudgetClient
  let B := `SquareIce.Analysis.NonperiodicWalkEnergy.SignedCovarianceBudget
  let C := B ++ `Client
  let expectedSource : Array Name := #[
    B ++ `negativeCovarianceTerm,
    B ++ `negativeCovarianceMass,
    B ++ `negativeCovarianceTerm_nonneg,
    B ++ `realCovarianceTerm_add_negativeCovarianceTerm_nonneg,
    B ++ `summable_negativeCovarianceTerm,
    B ++ `negativeCovarianceMass_nonneg,
    B ++ `negativeCovarianceTerm_eq_zero_of_covariance_nonneg,
    B ++ `negativeCovarianceMass_eq_zero_of_covariance_nonneg,
    B ++ `negativeCovarianceTerm_zero,
    B ++ `walkDualEnergy_evenLift_eq_tsum_realCovarianceTerm,
    B ++ `diagonal_le_walkDualEnergy_add_negativeCovarianceMass,
    B ++ `diagonal_sub_negativeCovarianceMass_le_walkDualEnergy,
    B ++ `two_mul_diagonal_sub_two_mul_negativeCovarianceMass_le_hMinusEnergy,
    B ++ `hMinusEnergy_lower_of_negativeCovarianceBudget,
    B ++ `sqrt_log_two_mass_le_massiveResponse_of_negativeCovarianceBudget,
    B ++ `one_le_hMinusEnergy_horizontal_of_mem_smallMass_of_budget,
    B ++ `horizontal_sqrt_log_le_massiveResponseTrace_of_smallMass_of_budget]
  let expectedClient : Array Name := #[
    C ++ `negativeCovarianceMass_one_eq_zero,
    C ++ `rowModel_physical_diagonal_term_exceeds_energy_at_exp_neg_1024,
    C ++ `rowModel_negativeCovarianceMass_pos_at_exp_neg_1024,
    C ++ `rowModel_physical_signed_covariance_and_budget_client]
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
          logInfo m!"SIGNED-BUDGET-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SIGNED-BUDGET-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"SIGNED-BUDGET-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"SIGNED-BUDGET-MODULE-OK|{target}"
    logInfo m!"SIGNED-BUDGET-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"SIGNED-BUDGET-AUDIT-OK|two modules"
  logInfo m!"SIGNED-BUDGET-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
