import SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMomentClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the ratio-128 shell proof
and its exact explicit regularization client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let mainModule := `SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
  let clientModule := `SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMomentClient
  let B := `SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
  let C := `SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment.Client
  let expectedSource : Array Name := #[
    B ++ `ratio128Levels,
    B ++ `ratio128Scale,
    B ++ `ratio128Levels_zero,
    B ++ `cast_ratio128Scale,
    B ++ `ratio128Scale_outer,
    B ++ `sixteen_le_ratio128Scale,
    B ++ `sq_componentPotentialOrZero_le_rootedShellEnergy_of_active,
    B ++ `four_le_physicalSameScaleMoment_of_good_of_isActiveAt,
    B ++ `coherent_integral_originalSecondMoment_eq_physical,
    B ++ `exists_manuscriptNestedSignedCircuits_of_twoOrientation,
    B ++ `exists_ratio128_active_component_of_manuscript,
    B ++ `four_le_sum_ratio128_physical_of_twoOrientation,
    B ++ `four_mul_measureReal_le_sum_integral_ratio128_physical,
    B ++ `mass_le_representedOuter,
    B ++ `represented_mass_toReal_pos,
    B ++ `represented_mass_toReal_sq_le_measureReal_twoOrientation,
    B ++ `four_mul_represented_mass_toReal_sq_le_sum_integral_original,
    B ++ `norm_ratio128_sq_eq_originalPhaseAverage,
    B ++ `four_mul_represented_mass_toReal_sq_le_norm_ratio128,
    B ++ `ratio128Levels_fixedRatioBlock,
    B ++ `represented_fixedRatio_unaveraged_shell_certificate,
    B ++ `actual_fixedRatio_unaveraged_shell_certificate,
    B ++ `actual_fixedRatio_pos_at_ratio128Scale]
  let expectedClient : Array Name := #[
    C ++ `represented_fixedRatio_transverse_linear_explicit_shell_client]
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
          logInfo m!"FIXED-RATIO-SHELL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"FIXED-RATIO-SHELL-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"FIXED-RATIO-SHELL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"FIXED-RATIO-SHELL-MODULE-OK|{target}"
    logInfo m!"FIXED-RATIO-SHELL-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"FIXED-RATIO-SHELL-AUDIT-OK|two modules"
  logInfo m!"FIXED-RATIO-SHELL-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
