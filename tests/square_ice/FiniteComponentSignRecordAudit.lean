import SquareIce.TorusLimit.FiniteComponentSignRecordClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

/-! Complete dynamic compiler-attributed inventory for the finite component/sign
record and both clients. Public/generated, private and metadata-only entries are
retained. Every available declaration receives a full `@` signature and both
kernel-printed and independently collected axiom reports. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.TorusLimit.FiniteComponentSignRecord, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.ComponentSignRecord,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.selectedComponentSignRecord,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.selectedRightmostComponentFaceOrZero_eq_of_selectedField_eq,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.measurable_selectedComponentSignRecord,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.selectedComponentSignRecord_boundedComponentFlip,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.reverseRecordedSign,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.map_reverseRecordedSign_selectedComponentSignRecord,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.measure_selectedComponentSignRecord_false_eq_true_of_map_reverse,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.measureReal_selectedComponentSignRecord_false_div_geometry_of_map_reverse,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.commonLimit_map_reverseRecordedSign_selectedComponentSignRecord]),
    (`SquareIce.TorusLimit.FiniteComponentSignRecordClient, #[
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.commonLimit_measure_selectedComponentSignRecord_false_eq_true,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.commonLimit_conditional_selectedComponentSignRecord_probability,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.selectedRightmostComponentFace_defect,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.nativeOddSign_defect,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.selectedComponentSignRecord_defect,
      `SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client.selectedComponentSignRecord_defect_flip])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalAll : Nat := 0
  let mut publicAll : Nat := 0
  let mut privateAll : Nat := 0
  let mut metadataAll : Nat := 0
  let mut unavailableAll : Nat := 0
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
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
        logInfo m!"FINITERECORD-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"FINITERECORD-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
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
      logInfo m!"FINITERECORD-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axiomReport}"
    totalAll := totalAll + declarations.size
    publicAll := publicAll + publicGenerated
    privateAll := privateAll + privateCount
    metadataAll := metadataAll + artifacts
    unavailableAll := unavailableAll + artifactAxiomInfoUnavailable
    logInfo m!"FINITERECORD-MODULE-COUNTS|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomInfoUnavailable}"
  logInfo m!"FINITERECORD-AUDIT-COUNTS|total={totalAll}|publicGenerated={publicAll}|private={privateAll}|metadataOnly={metadataAll}|axiomInfoUnavailable={unavailableAll}"
