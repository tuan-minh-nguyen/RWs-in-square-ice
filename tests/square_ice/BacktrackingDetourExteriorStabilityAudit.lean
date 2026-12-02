import SquareIce.TorusLimit.BacktrackingDetourExteriorStabilityClient
import Lean.Util.CollectAxioms

/-! Complete dynamic signature and logical-dependency inventory. Public,
private, generated and metadata-only compiler-attributed entries are retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array Name := #[
    `SquareIce.TorusLimit.BacktrackingDetourExteriorStability,
    `SquareIce.TorusLimit.BacktrackingDetourExteriorStabilityClient]
  let P := `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior
  let C := `SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.NativeClient
  let expectedSource : Array Name := #[
    P ++ `lowerArcRegion,
    P ++ `eqOn_replacement_of_sameLowerArcExterior,
    P ++ `signed_nodup_replacement_of_sameLowerArcExterior,
    P ++ `selfAvoidingPathCrossingAtStartIndex_replacement_of_sameLowerArcExterior,
    P ++ `zeroWindingExteriorConditionalLaw_replacement_of_mem_support,
    P ++ `adaptiveZeroWindingExteriorConditionalLaw_replacement_of_mem_support]
  let expectedClient : Array Name := #[
    C ++ `lowerArcSpins,
    C ++ `lowerArcPerturbedHeight,
    C ++ `lowerArcPerturbedHeight_oneLipschitz,
    C ++ `lowerArcPerturbedHeight_zero,
    C ++ `lowerArcPerturbedState,
    C ++ `normalizedHeight_lowerArcPerturbedState,
    C ++ `mem_lowerArcRegion_iff,
    C ++ `lexEnvelopeHeight_eq_perturbed_outside_lowerArc,
    C ++ `lowerArcPerturbedHeight_two40,
    C ++ `lowerArcPerturbedHeight_three39,
    C ++ `not_signed_lowerArcPerturbedHeight,
    C ++ `lowerArcPerturbed_replacement_selfAvoiding,
    C ++ `normalized_lowerArcPerturbed_replacement_selfAvoiding,
    C ++ `normalized_lowerArcPerturbation_client]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut grandTotal : Nat := 0
  let mut grandPrivate : Nat := 0
  let mut grandMetadata : Nat := 0
  for target in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == targets[0]! then expectedSource else expectedClient
    unless expected.all indexed.contains do
      let missing := expected.filter (fun name => !indexed.contains name)
      throwError "required declarations missing from {target}: {missing.toList}"
    let privateNeedle := "." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    let mut artifactFailures : Nat := 0
    for name in indexed do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        let compilerArtifact := 1 < (name.toString.splitOn "._at_.").length ||
          name.toString.startsWith "_private.Init."
        unless 1 < (name.toString.splitOn privateNeedle).length || compilerArtifact do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
      match fullEnv.find? name with
      | some info =>
          logInfo m!"BACKTRACK-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"BACKTRACK-METADATA-ONLY|{target}|{visibility}|{name}|signatureUnavailable=true"
      let axiomReport ← try
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError "forbidden axioms for {name}: {axioms.toList}"
        pure m!"{axioms.toList}"
      catch err =>
        if (fullEnv.find? name).isSome then
          throwError "collectAxioms failed for {name}: {err.toMessageData}"
        artifactFailures := artifactFailures + 1
        pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
      logInfo m!"BACKTRACK-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    grandTotal := grandTotal + indexed.size
    grandPrivate := grandPrivate + privateCount
    grandMetadata := grandMetadata + artifacts
    logInfo m!"BACKTRACK-AUDIT-OK|{target}"
    logInfo m!"BACKTRACK-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInfoUnavailable={artifactFailures}"
  logInfo m!"BACKTRACK-AUDIT-OK"
  logInfo m!"BACKTRACK-AUDIT-COUNTS|total={grandTotal}|private={grandPrivate}|metadataOnly={grandMetadata}"
