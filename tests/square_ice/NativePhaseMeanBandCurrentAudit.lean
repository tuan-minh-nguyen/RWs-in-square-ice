import SquareIce.InfiniteVolume.NativePhaseMeanBandCurrent
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

#check @SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_increment_toLp
#check @SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_bandFaceL4_le_dyadicRate
#check @SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_current_majorant

/-! Full dynamic module-index audit. Every public, generated, canonical-private,
and index-only entry is reported. Available entries receive an explicit full
signature and both kernel-printed and collected axiom reports. Missing
`ConstantInfo` is labelled, and `collectAxioms` is still attempted. -/

run_cmd do
  let env ← getEnv
  let target := `SquareIce.InfiniteVolume.NativePhaseMeanBandCurrent
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  let expected : Array Name := #[
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicField,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.fixedPhaseIncrementComplex,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.coeFn_fixedPhaseIncrementComplex,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_increment_toLp,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.norm_fixedPhaseIncrementComplex_le_of_crossingArmTails,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.norm_phaseMeanDyadicBand_increment_le_of_crossingArmTails,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_bandFaceL4_le_geometric,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.dyadicIncrementFourthRate_le_half,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.dyadicIncrementFourthRate_pow_le_dyadicRate,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_bandFaceL4_le_dyadicRate,
    `SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent.phaseMeanDyadicBand_current_majorant]
  unless expected.all indexed.contains do
    throwError "a required native band-current declaration is absent from {target}"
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
        logInfo m!"NATIVE-BAND-SIGNATURE|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"NATIVE-BAND-COMPILER-ARTIFACT-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"NATIVE-BAND-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
  logInfo m!"NATIVE-BAND-AUDIT-OK|{target}"
  logInfo m!"NATIVE-BAND-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerArtifactsWithoutConstantInfo={artifacts}|compilerArtifactAxiomMetadataUnavailable={artifactAxiomFailures}"
