import SquareIce.Probability.OriginalBackwardExactPositiveMassClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit. Every compiler-attributed entry is
retained, including generated, private, and metadata-only entries. Available
constants receive full `@` signatures and individual axiom reports. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mainModule := `SquareIce.Probability.OriginalBackwardExactPositiveMass
  let clientModule := `SquareIce.Probability.OriginalBackwardExactPositiveMassClient
  let mainExpected : Array Name := #[
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.measure_quenched_realizedCount_eq,
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.measure_tiledAugmentedQuenched_realizedCount_eq_succ,
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.measure_tiledAugmentedQuenched_realizedCount_eq_zero,
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.measure_tiledAugmentedQuenched_realizedCount_ne_zero,
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_exactMass,
    `SquareIce.Probability.OriginalBackwardExactPositiveMass.lintegral_originalBackwardResidualIntervalMaxSqENN_le_exactCountMass]
  let clientExpected : Array Name := #[
    `SquareIce.Probability.OriginalBackwardExactPositiveMassClient.lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_le_exactCountMass]
  let auditModule : Name → Array Name → CommandElabM Unit := fun moduleName expected => do
    let some index := env.getModuleIdx? moduleName
      | throwError "candidate module is not imported: {moduleName}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {moduleName}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing: {missing.toList}"
    let privatePrefix := "_private." ++ moduleName.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactAxiomInfoUnavailable : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"EXACT-MASS-FULL-SIGNATURE|module={moduleName}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"EXACT-MASS-METADATA-ONLY-NO-CONSTANT-INFO|module={moduleName}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"EXACT-MASS-COLLECT-AXIOMS|module={moduleName}|{visibility}|{name}|{axiomReport}"
    logInfo m!"EXACT-MASS-MODULE-AUDIT-OK|module={moduleName}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
  auditModule mainModule mainExpected
  auditModule clientModule clientExpected
  logInfo "EXACT-MASS-DYNAMIC-AUDIT-OK modules=2"
