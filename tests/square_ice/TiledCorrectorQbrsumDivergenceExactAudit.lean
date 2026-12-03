import SquareIce.Probability.TiledCorrectorQbrsumDivergenceExactClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic module-index audit. Every compiler-attributed entry is
retained, including generated, private and metadata-only entries. Available
constants receive full `@` signatures and individual axiom reports. Metadata
artefacts stay in the census; any unavailable axiom attribution is fatal. -/
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mainModule := `SquareIce.Probability.TiledCorrectorQbrsumDivergenceExact
  let clientModule := `SquareIce.Probability.TiledCorrectorQbrsumDivergenceExactClient
  let mainExpected : Array Name := #[
    `SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExact.summable_measureReal_tiledAnnealedDivergenceCurrent_exception_coordinateDatum_exact]
  let clientExpected : Array Name := #[
    `SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExactClient.constantFour_qtnorm,
    `SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExactClient.linearRadius_constantFour_summable,
    `SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceExactClient.summable_divergenceCurrent_linearRadius_constantFour]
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
        logInfo m!"DIVERGENCE-EXACT-FULL-SIGNATURE|module={moduleName}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"DIVERGENCE-EXACT-METADATA-ONLY-NO-CONSTANT-INFO|module={moduleName}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms in {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        artifactAxiomInfoUnavailable := artifactAxiomInfoUnavailable + 1
        throwError "unavailable compiler axiom attribution for {name}: {err.toMessageData}"
      logInfo m!"DIVERGENCE-EXACT-COLLECT-AXIOMS|module={moduleName}|{visibility}|{name}|{axiomReport}"
    logInfo m!"DIVERGENCE-EXACT-MODULE-AUDIT-OK|module={moduleName}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|compilerMetadataAxiomInfoUnavailable={artifactAxiomInfoUnavailable}"
  auditModule mainModule mainExpected
  auditModule clientModule clientExpected
  logInfo "DIVERGENCE-EXACT-DYNAMIC-AUDIT-OK modules=2"
