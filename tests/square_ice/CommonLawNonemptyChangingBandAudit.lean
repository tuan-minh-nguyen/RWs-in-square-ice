import SquareIce.TorusLimit.CommonLawNonemptyChangingBand
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Independent dynamic full-module-index audit. Every compiler-attributed
entry is enumerated, including generated and canonical-private entries.
Available entries receive a full signature and both printed and collected
dependency reports. Metadata-only entries are labelled and still sent to
`collectAxioms`; failures are distinguished rather than silently omitted. -/

run_cmd do
  let env ← getEnv
  let target := `SquareIce.TorusLimit.CommonLawNonemptyChangingBand
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  let expected : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.components_flatStar_zero,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.normalizedValue_flatStar_zero,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.normalizedValue_flatStar_zero_sq,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.measureReal_flatStar_le_integral_normalizedValue_zero_sq,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.integral_normalizedValue_zero_sq_pos_of_flatEvent_pos,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand.commonLimit_nativeRealization_nonemptyChangingBand_of_eventual_floor]
  unless expected.all indexed.contains do
    throwError "a required nonempty-changing-band declaration is missing from {target}"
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
        logInfo m!"CHANGING-BAND-SIGNATURE|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"CHANGING-BAND-METADATA-ONLY-NO-CONSTANT-INFO|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declaration {name}: {err.toMessageData}"
      artifactAxiomFailures := artifactAxiomFailures + 1
      pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
    logInfo m!"CHANGING-BAND-COLLECT-AXIOMS|{visibility}|{name}|{axiomReport}"
  logInfo m!"CHANGING-BAND-AUDIT-OK|{target}"
  logInfo m!"CHANGING-BAND-AUDIT-COUNTS|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnlyWithoutConstantInfo={artifacts}|metadataOnlyAxiomMetadataUnavailable={artifactAxiomFailures}"
