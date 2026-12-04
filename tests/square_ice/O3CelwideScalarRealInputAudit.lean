import SquareIce.Analysis.O3CelwideScalarRealInputClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the genuine real scalar-wide
resolvent inputs and their corrected-manuscript-core mass-residual client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let sourceModule := `SquareIce.Analysis.O3CelwideScalarRealInput
  let clientModule := `SquareIce.Analysis.O3CelwideScalarRealInputClient
  let B := `SquareIce.Analysis.O3CelwideScalarRealInput
  let C := `SquareIce.Analysis.O3CelwideScalarRealInputClient
  let requiredSource : Array Name := #[
    B ++ `AeReal,
    B ++ `aeReal_zero,
    B ++ `AeReal.add,
    B ++ `AeReal.neg,
    B ++ `AeReal.sub,
    B ++ `AeReal.smul_real,
    B ++ `AeReal.translate,
    B ++ `aeReal_sum,
    B ++ `AeReal.walkResolvent,
    B ++ `AeReal.phaseForcingOne,
    B ++ `AeReal.phaseForcingTwo,
    B ++ `aeReal_comparisonV,
    B ++ `aeReal_comparisonW,
    B ++ `AeReal.coeFn_ofReal_re,
    B ++ `coeFn_spatialLp_ofReal_spatialReal,
    B ++ `coeFn_comparisonVSpatial_ofReal,
    B ++ `coeFn_comparisonWSpatial_ofReal,
    B ++ `realMassiveRep,
    B ++ `ae_phaseMassiveOperator_re,
    B ++ `ae_realMassiveRep_walkResolvent,
    B ++ `ae_realMassiveRep_walkResolvent_ofReal,
    B ++ `aeReal_dyadicObservable,
    B ++ `aeReal_averageObservable,
    B ++ `aeReal_averageObservable_two,
    B ++ `aeReal_regularizedBand,
    B ++ `aeReal_regularizedCutoff,
    B ++ `aeReal_regularizedCutoffLp,
    B ++ `aeReal_manuscriptCore]
  let requiredClient : Array Name := #[
    C ++ `nativeV_aeReal,
    C ++ `nativeW_aeReal,
    C ++ `coeFn_nativeV_spatial_ofReal,
    C ++ `coeFn_nativeW_spatial_ofReal,
    C ++ `nativeVGreenSource,
    C ++ `nativeWGreenSource,
    C ++ `nativeVGreenSource_aeReal,
    C ++ `nativeWGreenSource_aeReal,
    C ++ `nativeV_real_massive_equation,
    C ++ `nativeW_real_massive_equation,
    C ++ `manuscriptVGreenSource,
    C ++ `manuscriptWGreenSource,
    C ++ `manuscriptV,
    C ++ `manuscriptW,
    C ++ `manuscriptV_eq_comparisonV,
    C ++ `manuscriptW_eq_comparisonW,
    C ++ `manuscriptV_aeReal,
    C ++ `manuscriptW_aeReal,
    C ++ `manuscriptV_real_massive_equation,
    C ++ `manuscriptW_real_massive_equation,
    C ++ `manuscriptCore_projection_errors]
  let targets : Array (Name × Name × Array Name) := #[
    (sourceModule, B, requiredSource),
    (clientModule, C, requiredClient)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  for (target, baseNs, expected) in targets do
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
          logInfo m!"CELREAL-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CELREAL-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CELREAL-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CELREAL-MODULE-OK|{target}|prefix={baseNs}"
    logInfo m!"CELREAL-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CELREAL-AUDIT-OK|two modules"
  logInfo m!"CELREAL-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
