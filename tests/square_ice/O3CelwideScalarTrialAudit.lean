import SquareIce.Analysis.O3CelwideScalarTrialClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and axiom audit for the scalar trial
geometry, cutoff moments, and their actual native-cutoff client. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let sourceModule := `SquareIce.Analysis.O3CelwideScalarTrial
  let momentsModule := `SquareIce.Analysis.O3CelwideScalarCutoffMoments
  let clientModule := `SquareIce.Analysis.O3CelwideScalarTrialClient
  let B := `SquareIce.Analysis.O3CelwideScalarTrial
  let M := `SquareIce.Analysis.O3CelwideScalarCutoffMoments
  let C := `SquareIce.Analysis.O3CelwideScalarTrialClient
  let requiredSource : Array Name := #[
    B ++ `spatial,
    B ++ `spatialLp_eq_translateLp,
    B ++ `spatialLp_forwardDifference,
    B ++ `forwardDifference_mul,
    B ++ `backwardCurl_mul_zero,
    B ++ `backwardCurl_mul_one,
    B ++ `inner_gradient_finiteBackwardCurl,
    B ++ `finiteBackwardCurl_mem_solZero,
    B ++ `trialPair_admissible,
    B ++ `norm_spatial_gradient_comparisonV_le,
    B ++ `norm_spatial_secondDifference_comparisonW_le,
    B ++ `latticePlateauCutoff_boundary,
    B ++ `latticePlateauCutoff_far,
    B ++ `actual_resolvent_trialPair_admissible]
  let requiredMoments : Array Name := #[
    M ++ `abs_latticePlateauCutoff_forwardDifference_le,
    M ++ `abs_gradient_latticePlateauCutoff_le,
    M ++ `cutoffForwardGradientLp,
    M ++ `norm_cutoffForwardGradient_comparisonV_le,
    M ++ `norm_cutoffBackwardCurl_comparisonW_le]
  let requiredClient : Array Name := #[
    C ++ `nativeV,
    C ++ `nativeW,
    C ++ `nativeTrialF,
    C ++ `nativeTrialJ,
    C ++ `native_trialPair_admissible,
    C ++ `native_spatial_gradient_fourth_moment,
    C ++ `native_cutoffForwardGradient_fourth_moment]
  let targets : Array (Name × Name × Array Name) := #[
    (sourceModule, B, requiredSource),
    (momentsModule, M, requiredMoments),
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
          logInfo m!"CELSCALAR-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"CELSCALAR-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err =>
          throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      logInfo m!"CELSCALAR-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
    totalAll := totalAll + indexed.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    logInfo m!"CELSCALAR-MODULE-OK|{target}|prefix={baseNs}"
    logInfo m!"CELSCALAR-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
  logInfo m!"CELSCALAR-AUDIT-OK|three modules"
  logInfo m!"CELSCALAR-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|compilerMetadataWithoutConstantInfo={metadataAll}"
