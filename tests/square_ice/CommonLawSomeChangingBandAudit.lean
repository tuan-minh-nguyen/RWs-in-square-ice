import SquareIce.TorusLimit.CommonLawSomeChangingBand
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Dynamic full-module-index audit for both new modules. Every attributed
entry is enumerated, including generated and canonical-private entries.
Available entries receive a full signature and both printed and collected
dependency reports. Metadata-only entries are labelled and still sent to
`collectAxioms`; failures are distinguished rather than silently omitted. -/

run_cmd do
  let env ← getEnv
  let coherent := `SquareIce.Components.CoherentSomeChangingBand
  let common := `SquareIce.TorusLimit.CommonLawSomeChangingBand
  let expectedCoherent : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.rootedShellEnergy_pos_of_active,
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.physicalSameScaleMoment_pos_of_good_of_isActiveAt,
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.ae_exists_physicalSameScaleMoment_pos,
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.physicalSameScaleMoment_self_nonneg,
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.originalUnsignedCrossKernel_eq_physicalSameScaleMoment,
    `SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand.exists_integral_normalizedValue_sq_pos]
  let expectedCommon : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSomeChangingBand.commonLimit_nativeRealization_someChangingBand]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for target in #[coherent, common] do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if indexed.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    let expected := if target == coherent then expectedCoherent else expectedCommon
    unless expected.all indexed.contains do
      throwError "a required changing-sector declaration is missing from {target}"
    let privatePrefix := "_private." ++ target.toString ++ "."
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
          logInfo m!"SOME-CHANGING-BAND-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
          let stx := mkIdent name
          elabCommand (← `(command| #check @$stx))
          elabCommand (← `(command| #print axioms $stx))
      | none =>
          artifacts := artifacts + 1
          logInfo m!"SOME-CHANGING-BAND-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"SOME-CHANGING-BAND-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
    logInfo m!"SOME-CHANGING-BAND-AUDIT-OK|{target}"
    logInfo m!"SOME-CHANGING-BAND-AUDIT-COUNTS|module={target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnlyWithoutConstantInfo={artifacts}|metadataOnlyAxiomMetadataUnavailable={artifactAxiomFailures}"
