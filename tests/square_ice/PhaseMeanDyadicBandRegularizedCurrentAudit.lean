import SquareIce.InfiniteVolume.PhaseMeanDyadicBandRegularizedCurrent
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_regularized_summableSlice

/-! Complete dynamic module-index audit. Public, generated, canonical-private,
and metadata-only entries are all enumerated. Every available entry receives a
full signature and both kernel-printed and collected axiom reports. An index
entry without `ConstantInfo` is explicitly labelled, and `collectAxioms` is
still attempted. -/
run_cmd do
  let env ← getEnv
  let target := `SquareIce.InfiniteVolume.PhaseMeanDyadicBandRegularizedCurrent
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  let expected : Array Name := #[
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_regularized_summableSlice]
  unless expected.all indexed.contains do
    throwError "the regularized phase-mean current theorem is absent from {target}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut artifactAxiomFailures : Nat := 0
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
        logInfo m!"PHASE-MEAN-CURRENT-SIGNATURE|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"PHASE-MEAN-CURRENT-COMPILER-ARTIFACT-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
      artifactAxiomFailures := artifactAxiomFailures + 1
      pure m!"UNAVAILABLE_COMPILER_ARTIFACT: {err.toMessageData}"
    logInfo m!"PHASE-MEAN-CURRENT-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
  logInfo m!"PHASE-MEAN-CURRENT-AUDIT-OK|{target}"
  logInfo m!"PHASE-MEAN-CURRENT-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerArtifactsWithoutConstantInfo={artifacts}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailures}"
