import SquareIce.Analysis.O2CelwideVarianceClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the literal celwide
variance source and its actual angular client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let sourceModule := `SquareIce.Analysis.O2CelwideVariance
  let clientModule := `SquareIce.Analysis.O2CelwideVarianceClient
  let B := `SquareIce.Analysis.O2CelwideVariance
  let C := `SquareIce.Analysis.O2CelwideVarianceClient
  let expectedSource : Array Name := #[
    B ++ `nativeSupport,
    B ++ `nativeWeights,
    B ++ `manuscriptIndices,
    B ++ `manuscriptCore,
    B ++ `celwideTransverseEnergy,
    B ++ `celwideDeterministicV,
    B ++ `manuscriptIndices_eq,
    B ++ `manuscriptCore_eq_shiftedCutoff,
    B ++ `norm_translate_neg_step_sub_manuscriptBand_le,
    B ++ `norm_translate_neg_step_sub_manuscriptCore_le,
    B ++ `integral_lambda_manuscriptCore_le,
    B ++ `manuscriptCore_inner_eq_ofReal_re,
    B ++ `integral_angularCharacter_manuscriptCore,
    B ++ `celwideDeterministicV_eq_angular,
    B ++ `exists_manuscriptCore_spectralTrace,
    B ++ `actual_celwide_variance_real_client]
  let expectedClient : Array Name := #[
    C ++ `actual_celwide_variance_angular_client]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array (Name × Array Name) := #[
    (sourceModule, expectedSource), (clientModule, expectedClient)]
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
          logInfo m!"CELWIDE-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CELWIDE-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CELWIDE-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CELWIDE-MODULE-OK|{target}"
    logInfo m!"CELWIDE-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CELWIDE-AUDIT-OK|two modules"
  logInfo m!"CELWIDE-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
